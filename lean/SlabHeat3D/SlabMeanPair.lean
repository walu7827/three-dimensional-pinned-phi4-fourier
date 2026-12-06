import SlabHeat3D.DiagramMean
import SlabHeat3D.FourthNormal
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {n M k : ℕ} [NeZero M]
local notation "Ph" => Phase n M
local notation "TG" => Function.HasTemperateGrowth
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "V₀" => (slabVolume n M:ℂ)

/-- The sesquilinear pair in the two mean squares of R14 (121).
The momentum reversal belongs to the separate true source read. -/
def slabPair (μ : Measure Ph) (f g : Ph → ℂ) :=
  (∫ x,conj (f x)*g x ∂μ)/V₀

def slabPower (μ : Measure Ph) (f : Ph → ℂ) :=
  (∫ x,‖f x‖^2 ∂μ)/slabVolume n M

theorem slabPower_nonneg (μ : Measure Ph) (f : Ph → ℂ) : 0≤slabPower μ f :=
  div_nonneg (integral_nonneg (fun _ => sq_nonneg _)) slab_volume_pos.le

theorem slabPair_self (μ : Measure Ph) (f : Ph → ℂ) :
    ‖slabPair μ f f‖=slabPower μ f := by
  have e (x) : conj (f x)*f x=((‖f x‖^2:ℝ):ℂ) := by
    rw [Complex.ofReal_pow,Complex.conj_mul']
  unfold slabPair slabPower
  simp_rw [e,integral_complex_ofReal,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (slab_volume_pos (n:=n) (M:=M)).le,
    abs_of_nonneg (show 0≤∫ x,‖f x‖^2 ∂μ from integral_nonneg fun _ => sq_nonneg _)]

omit [NeZero M] in
theorem slabPair_swap (μ : Measure Ph) (f g : Ph → ℂ) :
    slabPair μ f g=conj (slabPair μ g f) := by
  simp only [slabPair,map_div₀,Complex.conj_ofReal,←integral_conj,map_mul,
    starRingEnd_self_apply,mul_comm]

variable (μ : Measure (Phase n M)) (law : μ=gibbs n M ν 1 ε ∨
  μ=referenceGibbs (hartreeEnergyRoot n M hν zero_le_one he hs))

include law in
theorem mean_integrable {f : Ph → ℂ} (h : TG f) : Integrable f μ := by
  rcases law with rfl|rfl
  · letI := gibbs_probability (n:=n) (M:=M) hν zero_le_one he
    exact (temperate_complex_mem hν zero_le_one he h).integrable (by norm_num)
  · exact fourth_complex_integrable hν he hs h

include law in
theorem slabPair_reads {f : Ph → ℂ} (h : TG f) : ReadsPolys k (slabPair μ f) where
  add := by
    intro g p hg hp
    have a : TG (fun x => conj (f x)) :=
      Complex.conjCLE.toContinuousLinearMap.hasTemperateGrowth.comp h
    have b (u : Ph → ℂ) (hu : u ∈ phasePolys n M k) :
        Integrable (fun x => conj (f x)*u x) μ :=
      mean_integrable hν he hs μ law (a.mul (phase_polys_growth hu))
    simp only [slabPair,Pi.add_apply,mul_add,integral_add (b g hg) (b p hp),add_div]
  scale := by
    intro g _ z
    simp only [slabPair,Pi.smul_apply,smul_eq_mul,mul_left_comm _ z,
      integral_const_mul,mul_div_assoc]

include law in
theorem odd_slabPair {f : Ph → ℂ} (h : TG f) (odd : ∀ x,f (slabReflection x)= -f x)
    (g : Ph → ℂ) : centeredPair μ f g/V₀=slabPair μ f g := by
  have ref : MeasurePreserving slabReflection μ μ := by
    rcases law with rfl|rfl
    · exact true_slab_reflection ν ε
    · exact mirror_reference hν he hs
  have e := ref.hasLaw.integral_comp (mean_integrable hν he hs μ law h).aestronglyMeasurable
  change (∫ x,f (slabReflection x) ∂μ)=∫ x,f x ∂μ at e
  simp_rw [odd,integral_neg] at e
  have t : (2:ℂ)*(∫ x,f x ∂μ)=0 := by linear_combination -e
  have z := (mul_eq_zero.mp t).resolve_left (by norm_num)
  simp [centeredPair,z,slabPair]

end
end SlabHeat3D.EulerSum
