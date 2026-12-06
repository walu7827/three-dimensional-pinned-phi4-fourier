import SlabHeat3D.NormalModePencil
import SlabHeat3D.SlabCovarianceModes
namespace SlabHeat3D
open Matrix Complex Set MeasureTheory
open scoped Matrix BigOperators
noncomputable section

theorem laplace_finite_sum {a : Type*} [Fintype a] (z : ℂ) (f : a → ℝ → ℂ) (c : a → ℂ)
    (hi : ∀ j,IntegrableOn (fun t => laplaceWeight z t*f j t) (Ioi (0:ℝ))) :
    timeLaplace z (fun t => ∑ j,c j*f j t)=∑ j,c j*timeLaplace z (f j) := by
  unfold timeLaplace; simp only [Finset.mul_sum]
  have eq (t : ℝ) (j : a) : laplaceWeight z t*(c j*f j t)=c j*(laplaceWeight z t*f j t) := by ring
  simp_rw [eq]; rw [integral_finset_sum _ (fun j _ => (hi j).const_mul (c j))]
  apply Finset.sum_congr rfl; intro j _
  exact MeasureTheory.integral_const_mul (c j) (fun t : ℝ => laplaceWeight z t*f j t)

variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "L" => Fin (n+1)

theorem native_position_laplace_integrable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
    {v : Field n M} (hv : ∀ i,0≤v i) {i : S} {x : ℝ → Phase n M}
    (hx : IsNativeGreenPath (hartreeMatrix ν g ε v) i x) {z : ℂ} (hz : 0<z.re) (j : S) :
    IntegrableOn (fun t => laplaceWeight z t*((x t).1 j:ℂ)) (Ioi (0:ℝ)) := by
  have h := native_complex_wave_column hν hg hε hv hx
  exact laplace_integrable_of_bounded hz (continuous_iff_continuousAt.mpr (fun t => (h.position t j).continuousAt))
    (fun t ht => ((h.bounded j).choose_spec t ht).1)

theorem layered_mode_laplace {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
    (v : L → ℝ) (hv : ∀ l,0≤v l) (k : Face M) {x : S → ℝ → Phase n M}
    (hx : ∀ i,IsNativeGreenPath (hartreeMatrix ν g ε (fun i : S => v i.1)) i (x i))
    {z : ℂ} (hz : 0<z.re) (i : S) (l : L) :
    let N := normalModeMatrix ν g ε v k
    timeLaplace z (fun t => faceFourier k (x i t).1 l)=
      (N⁻¹ l i.1-(wavePencil N normalFriction z)⁻¹ l i.1)/z*faceCharacter k i.2 := by
  intro N
  let A := complexStiffness (hartreeMatrix ν g ε (fun i : S => v i.1))
  let B := wavePencil A faceFriction z
  let W := wavePencil N normalFriction z
  let F := faceProjection n k
  let H : Matrix S S ℂ := fun j i => timeLaplace z (fun t => ((x i t).1 j:ℂ))
  have v0 (j : S) : 0≤v j.1 := hv j.1
  have eq : H=z⁻¹ • (A⁻¹-B⁻¹) := by
    ext j r
    change H j r=z⁻¹*(A⁻¹ j r-B⁻¹ j r)
    rw [←div_eq_inv_mul]; exact (native_laplace_resolvent hν hg hε v0 hx hz).2 r j
  have ⟨_,_,a,b⟩ := layered_mode_green_matrices hν hg hε v hv k hz
  change F*A⁻¹=N⁻¹*F at a; change F*B⁻¹=W⁻¹*F at b
  have e : F*H=z⁻¹ • (N⁻¹*F-W⁻¹*F) := by rw [eq,Matrix.mul_smul,Matrix.mul_sub,a,b]
  have d := congrArg (fun T : Matrix L S ℂ => T l i) e
  change (F *ᵥ H.col i) l=z⁻¹*((N⁻¹*F) l i-(W⁻¹*F) l i) at d
  rw [face_projection_action,face_projection_column,face_projection_column] at d
  unfold faceFourier complexLayerPair
  rw [laplace_finite_sum _ (fun a t => ((x i t).1 (l,a):ℂ)) _ (fun a => native_position_laplace_integrable hν hg hε v0 (hx i) hz (l,a))]
  exact d.trans (by ring)

def cutoffLayers (n M : ℕ) [NeZero M] {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
    (hs : 3*ε<ν^4) (R : ℕ) (l : Fin (n+1)) :=
  cutoffProfile R (hartreeProfile n M hν hg hε hs) (periodicHartreeValue hν hg hε n M hs) (l,0)

theorem physical_cutoff_layers {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
    (hs : 3*ε<ν^4) (R : ℕ) (i : S) :
    cutoffProfile R (hartreeProfile n M hν hg hε hs) (periodicHartreeValue hν hg hε n M hs) i=
      cutoffLayers n M hν hg hε hs R i.1 := by
  rcases i with ⟨l,a⟩; unfold cutoffLayers cutoffProfile
  rw [physical_hartree_constant_on_layer hν hg hε hs l a 0]

theorem physical_cutoff_mode_laplace {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
    (hs : 3*ε<ν^4) (R : ℕ) {z : ℂ} (hz : 0<z.re) (k : Face M) (i : S) (l : L) :
    let N := normalModeMatrix ν g ε (cutoffLayers n M hν hg hε hs R) k
    timeLaplace z (fun t => faceFourier k (fun j => cutoffPositionReading n M hν hg hε hs R t i j) l)=
      (N⁻¹ l i.1-(wavePencil N normalFriction z)⁻¹ l i.1)/z*faceCharacter k i.2 := by
  let u := cutoffLayers n M hν hg hε hs R
  let v := hartreeProfile n M hν hg hε hs
  let c := periodicHartreeValue hν hg hε n M hs
  have hv (j : S) : 0≤v j := ((physical_hartree_self_consistent hν hg hε hs).1 j).1.le
  have hc : 0≤c := (physical_periodic_hartree_value hν hg hε n M hs).1.le
  have eq : cutoffProfile R v c=fun a : S => u a.1 := funext (physical_cutoff_layers hν hg hε hs R)
  have hu (l : L) : 0≤u l := cutoff_profile_nonneg hv hc R (l,0)
  unfold cutoffPositionReading; change timeLaplace z (fun t => faceFourier k (nativeGreenPath (hartreeMatrix ν g ε (cutoffProfile R v c)) i t).1 l)=_
  rw [eq]; exact layered_mode_laplace hν hg hε u hu k (native_green_path_solves _) hz i l

end
end SlabHeat3D
