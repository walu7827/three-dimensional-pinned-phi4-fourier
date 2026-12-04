import SlabHeat3D.WaveGreenResolvent
import SlabHeat3D.HartreeCutoffDynamics
namespace SlabHeat3D
open Matrix Complex
open scoped Matrix BigOperators
noncomputable section
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M

def complexStiffness {ι : Type*} (K : Matrix ι ι ℝ) : Matrix ι ι ℂ := K.map Complex.ofRealHom

def faceFriction (i : S) : ℂ := (friction i:ℂ)

omit [NeZero M] in
theorem abs_coordinate_le_leg_length {ι : Type*} [Fintype ι] (q : ι → ℝ) (j : ι) : |q j|≤legLength q := by
  have e := Finset.single_le_sum (fun k (_ : k∈Finset.univ) => sq_nonneg (q k)) (Finset.mem_univ j)
  change q j^2≤legMass q at e
  rw [←leg_length_sq,←sq_abs] at e
  exact le_of_sq_le_sq e (Real.sqrt_nonneg _)

theorem native_complex_wave_column {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
    {v : Field n M} (hv : ∀ i,0≤v i) {i : S} {x : ℝ → Phase n M}
    (hx : IsNativeGreenPath (hartreeMatrix ν g ε v) i x) :
    ComplexWaveColumn (complexStiffness (hartreeMatrix ν g ε v)) faceFriction
      (fun t k => ((x t).1 k:ℂ)) (fun t k => ((x t).2 k:ℂ)) := by
  constructor
  · intro t k
    have h : HasDerivAt (fun s => (x s).1) (x t).2 t := (hx.deriv t).fst
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mp h k)
  · intro t k
    let K := hartreeMatrix ν g ε v
    have h : HasDerivAt (fun s => (x s).2) (fun j => -(K *ᵥ (x t).1) j-friction j*(x t).2 j) t := (hx.deriv t).snd
    have b := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mp h k)
    change HasDerivAt _ ((-(K *ᵥ (x t).1) k-friction k*(x t).2 k:ℝ):ℂ) _ at b
    rw [Complex.ofReal_sub,Complex.ofReal_neg,Complex.ofReal_mul] at b
    have e := Complex.ofRealHom.map_mulVec K (x t).1 k
    change ((K *ᵥ (x t).1) k:ℂ)=(complexStiffness K *ᵥ (fun j => ((x t).1 j:ℂ))) k at e
    rwa [e] at b
  · intro j; refine ⟨1/ν^2+1/ν,?_⟩; intro t ht
    obtain ⟨b,c⟩ := native_green_energy hν hg hε hv hx ht
    simp only [Complex.norm_real,Real.norm_eq_abs]
    exact ⟨((abs_coordinate_le_leg_length _ j).trans b).trans (le_add_of_nonneg_right (by positivity)),
      ((abs_coordinate_le_leg_length _ j).trans c).trans (le_add_of_nonneg_left (by positivity))⟩

theorem native_laplace_resolvent {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
    {v : Field n M} (hv : ∀ i,0≤v i) {x : S → ℝ → Phase n M}
    (hx : ∀ i,IsNativeGreenPath (hartreeMatrix ν g ε v) i (x i)) {z : ℂ} (hz : 0<z.re) :
    let K := complexStiffness (hartreeMatrix ν g ε v)
    IsUnit (wavePencil K faceFriction z) ∧ ∀ i j,timeLaplace z (fun t => ((x i t).1 j:ℂ))=
      (K⁻¹ j i-(wavePencil K faceFriction z)⁻¹ j i)/z := by
  let K := hartreeMatrix ν g ε v
  have kg : complexStiffness K*complexStiffness K⁻¹=1 := by
    change Complex.ofRealHom.mapMatrix K*Complex.ofRealHom.mapMatrix K⁻¹=1
    rw [←map_mul,Matrix.mul_nonsing_inv K (K.isUnit_iff_isUnit_det.mp (physical_hartree_posDef hν hg hε hv).isUnit),map_one]
  exact wave_green_laplace_resolvent kg (fun i => native_complex_wave_column hν hg hε hv (hx i))
    (fun i j => by rw [(hx i).initial]; rfl) (fun i j => by rw [(hx i).initial]; simp) hz

theorem physical_position_laplace {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (hs : 3*ε<ν^4)
    {z : ℂ} (hz : 0<z.re) (i j : S) :
    let U := hartreeEnergyRoot n M hν hg hε hs
    let K := complexStiffness (physicalHartree n M hν hg hε hs)
    timeLaplace z (fun t => (positionReading U U⁻¹ t i j:ℂ))=(K⁻¹ j i-(wavePencil K faceFriction z)⁻¹ j i)/z := by
  intro U K
  have eq (t : ℝ) := physical_native_position_covariance hν hg hε hs i j t
  change ∀ t : ℝ,positionReading U U⁻¹ t i j=_ at eq
  simp_rw [eq]
  exact (native_laplace_resolvent hν hg hε (fun k => ((physical_hartree_self_consistent hν hg hε hs).1 k).1.le)
    (fun k => physical_green_path_solves hν hg hε hs k) hz).2 i j

theorem physical_cutoff_position_laplace {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (hs : 3*ε<ν^4)
    (R : ℕ) {z : ℂ} (hz : 0<z.re) (i j : S) :
    let v := hartreeProfile n M hν hg hε hs
    let c := periodicHartreeValue hν hg hε n M hs
    let K := complexStiffness (hartreeMatrix ν g ε (cutoffProfile R v c))
    timeLaplace z (fun t => (cutoffPositionReading n M hν hg hε hs R t i j:ℂ))=
      (K⁻¹ j i-(wavePencil K faceFriction z)⁻¹ j i)/z := by
  intro v c K
  have hv (j : S) : 0≤v j := ((physical_hartree_self_consistent hν hg hε hs).1 j).1.le
  have hc : 0≤c := (physical_periodic_hartree_value hν hg hε n M hs).1.le
  exact (native_laplace_resolvent hν hg hε (cutoff_profile_nonneg hv hc R) (native_green_path_solves _) hz).2 i j

end
end SlabHeat3D
