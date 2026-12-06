import SlabHeat3D.ForcePairGap
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Interval ContDiff FourierTransform
open scoped Matrix
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
local notation "Ph" => Phase n M
local notation "Quad" => J → J → ℂ
local notation "TG" => Function.HasTemperateGrowth
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4) (hn : 0<n)
local notation "unitSpring" => (zero_le_one : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M hν unitSpring he hs
local notation "ρ" => referenceGibbs W
local notation "G" => gibbs n M ν 1 ε
local notation "C" => hartreeProfile n M hν unitSpring he hs
local notation "H" => harmonicTransition W
local notation "Root" => Matrix I I ℝ
local notation "qrow" => (fun i : I => energyTestRow W (siteTestRow i))
local notation "prow" => (fun i : I => (Pi.single (Sum.inr i) 1 : J → ℝ))
open ProbabilityTheory
local notation "Ω" => PreparedSample n M
local notation "μ" => Measure.prod G (bathLaw M)
local notation "D" => decodeEnergy W⁻¹
local notation "S" => oneCoefficientFlow W
local notation "E" => recordEndpoint W
local notation "V" => slabVolume n M
local notation "e" => (fun a : J => (Pi.single a 1 : J → ℝ))

/-- Bilinear form of the covariance estimate needed from R10 (84),
in energy coordinates. Its size will carry the factor ε². -/
def ForceGapBound (U : Root) (ν ε R : ℝ) : Prop :=
  ∀ p q,|forceGap U ν ε p q|≤R*Real.sqrt (legMass p)*Real.sqrt (legMass q)

include hν he in
theorem force_gap_row_sum (U : Root) (t : ℝ) (p v : J → ℝ) :
    (∑ b,v b*forceGap U ν ε p (oneCoefficientFlow U t (e b)))=
      forceGap U ν ε p (oneCoefficientFlow U t v) := by
  let L := oneCoefficientFlow U t
  have m (b : J) : Integrable (fun x => chartRead U p x*chartRead U (L (e b)) x) G :=
    (physical_temperate_integrable hν unitSpring he
      ((chartRead U p).hasTemperateGrowth.mul (chartRead U (L (e b))).hasTemperateGrowth)).1
  have l (a) : L v a=∑ b,v b*L (e b) a := by
    rw [←coefficient_entry_apply]
    exact sum_congr rfl fun b _ => mul_comm _ _
  have d (y : J → ℝ) : L v ⬝ᵥ y=∑ b,v b*(L (e b) ⬝ᵥ y) := by
    simp only [dotProduct,l,sum_mul,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => mul_assoc _ _ _
  have u (x : Ph) : chartRead U (L v) x=∑ b,v b*chartRead U (L (e b)) x := by
    simp_rw [chart_read_value,d]
  change (∑ b,v b*forceGap U ν ε p (L (e b)))=forceGap U ν ε p (L v)
  simp only [forceGap,mul_sub,sum_sub_distrib,u]
  congr 1
  · simp_rw [←integral_const_mul]
    rw [←integral_finset_sum univ (fun b _ => (m b).const_mul (v b))]
    apply integral_congr_ae
    filter_upwards with x
    rw [mul_sum]
    exact sum_congr rfl fun b _ => mul_left_comm _ _ _
  · simp_rw [dotProduct_comm p,d]

theorem force_gap_vector {R : ℝ} (hr : 0≤R) (gap : ForceGapBound W ν ε R)
    {t : ℝ} (ht : 0≤t) (p : J → ℝ) :
    cLength (fun b => (forceGap W ν ε p (S t (e b)):ℂ))≤R*Real.sqrt (legMass p) := by
  let v := fun b => forceGap W ν ε p (S t (e b))
  have l : cLength (fun b => (v b:ℂ))=Real.sqrt (legMass v) := by
    simp [cLength,cMass,legMass]
  rw [l]
  rcases (Real.sqrt_nonneg (legMass v)).eq_or_lt with h|h
  · exact h.ge.trans (by positivity)
  apply le_of_mul_le_mul_right _ h
  rw [←sq,Real.sq_sqrt (leg_mass_nonneg _)]
  have d : legMass v=forceGap W ν ε p (S t v) := by
    simpa only [legMass,pow_two,v] using force_gap_row_sum hν he W t p v
  nth_rw 1 [d]
  exact (le_abs_self _).trans ((gap p _).trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (physical_one_coefficient_mass hν unitSpring he hs v ht)) (by positivity)))

end
end SlabHeat3D
