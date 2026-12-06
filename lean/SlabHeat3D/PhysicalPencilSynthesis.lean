import SlabHeat3D.SiteContourIntegral
namespace SlabHeat3D
open Matrix Complex Finset
open scoped Matrix BigOperators
noncomputable section
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "L" => Fin (n+1)

theorem projected_matrix_synthesis (A : Matrix S S ℂ) (N : Face M → Matrix L L ℂ)
    (eq : ∀ k,faceProjection n k*A=N k*faceProjection n k) (i j : S) :
    A j i=faceModeAverage (i.2-j.2) (fun k => N k j.1 i.1) := by
  let f := fun a : Face M => A (j.1,a) i
  have mode (k : Face M) : (∑ a : Face M,faceCharacter k a*f a)=N k j.1 i.1*faceCharacter k i.2 := by
    have e := congrArg (fun T : Matrix L S ℂ => T j.1 i) (eq k)
    change ((faceProjection n k) *ᵥ A.col i) j.1=(N k*faceProjection n k) j.1 i at e
    rw [face_projection_action,face_projection_column] at e; exact e
  have recov := complex_face_reconstruction f j.2
  simp_rw [mode] at recov
  unfold faceModeAverage
  apply (eq_div_iff (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne M)))).mpr
  rw [mul_comm]
  change (M:ℂ)^2*f j.2=_
  rw [←recov]; apply sum_congr rfl; intro k _
  rw [sub_eq_add_neg,face_character_add]; ring

theorem complex_stiffness_inverse {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ) (hu : IsUnit K) :
    (complexStiffness K)⁻¹=complexStiffness K⁻¹ := by
  apply Matrix.inv_eq_right_inv
  change Complex.ofRealHom.mapMatrix K*Complex.ofRealHom.mapMatrix K⁻¹=1
  rw [←map_mul,Matrix.mul_nonsing_inv K (K.isUnit_iff_isUnit_det.mp hu),map_one]

def siteExactGreen {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4) (i j : S) (z : ℂ) :=
  faceModeAverage (i.2-j.2) (fun k => (slabModePencil hν hε hs n M k z)⁻¹ j.1 i.1)

def siteFiniteGreen {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4) (i j : S) (z : ℂ) (J : ℕ) :=
  faceModeAverage (i.2-j.2) (fun k => finiteMirrorGreen hν hε hs n M k z (contourSmallRoot (slabBulkMass hν hε hs n M k) z) j.1 i.1 J)

theorem physical_pencil_synthesis {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4) (i j : S) {z : ℂ} (hz : 0<z.re) :
    let hg : (0:ℝ)≤1 := by norm_num
    let v := cutoffProfile (n/5) (hartreeProfile n M hν hg hε hs) (periodicHartreeValue hν hg hε n M hs)
    let K := complexStiffness (hartreeMatrix ν 1 ε v)
    K⁻¹ j i=siteExactGreen hν hε hs i j 0 ∧ (wavePencil K faceFriction z)⁻¹ j i=siteExactGreen hν hε hs i j z := by
  intro hg v K
  let u := cutoffLayers n M hν hg hε hs (n/5)
  have vu : v=fun k : S => u k.1 := funext (physical_cutoff_layers hν hg hε hs _)
  have pos : ∀ l,0≤u l := fun l => cutoff_profile_nonneg
    (fun r => ((physical_hartree_self_consistent hν hg hε hs).1 r).1.le)
    (physical_periodic_hartree_value hν hg hε n M hs).1.le _ (l,0)
  have E (k : Face M) := layered_mode_green_matrices hν hg hε u pos k hz
  constructor
  · apply projected_matrix_synthesis
    intro k
    dsimp only [K]; rw [vu]
    simpa [slabModePencil,wavePencil,u] using (E k).2.2.1
  · apply projected_matrix_synthesis
    intro k; dsimp only [K]; rw [vu]; exact (E k).2.2.2

theorem face_mode_average_linear {M : ℕ} [NeZero M] (x : Face M) (f g : Face M → ℂ) (b : ℂ) :
    faceModeAverage x (fun k => b*(f k-g k))=b*(faceModeAverage x f-faceModeAverage x g) := by
  unfold faceModeAverage
  simp only [mul_sub]
  simp_rw [show ∀ k,faceCharacter k x*(b*f k)=b*(faceCharacter k x*f k) by intro k; ring,
    show ∀ k,faceCharacter k x*(b*g k)=b*(faceCharacter k x*g k) by intro k; ring]
  rw [sum_sub_distrib,←mul_sum,←mul_sum]; ring

theorem site_contour_error_eq {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4) (i j : S) (J : ℕ) (x t y : ℝ) :
    let z := verticalPoint x y
    siteContourError hν hε hs i j J x t y=(Complex.exp (z*t)*siteExactGreen hν hε hs i j z/z)-
      (Complex.exp (z*t)*siteFiniteGreen hν hε hs i j z J/z) := by
  intro z
  let f := fun k : Face M => (slabModePencil hν hε hs n M k z)⁻¹ j.1 i.1
  let g := fun k : Face M => finiteMirrorGreen hν hε hs n M k z (contourSmallRoot (slabBulkMass hν hε hs n M k) z) j.1 i.1 J
  change faceModeAverage _ (fun k => Complex.exp (z*t)*(f k-g k)/z)=_
  simp_rw [show ∀ k,Complex.exp (z*t)*(f k-g k)/z=(Complex.exp (z*t)/z)*(f k-g k) by intro k; ring]
  rw [face_mode_average_linear]; change _=Complex.exp (z*t)*faceModeAverage _ f/z-Complex.exp (z*t)*faceModeAverage _ g/z
  ring

end
end SlabHeat3D
