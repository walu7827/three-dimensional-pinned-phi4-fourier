import SlabHeat3D.ForceGapRows
import SlabHeat3D.ForceSourceRows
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

theorem force_position_length {t : ℝ} (ht : 0≤t) (i : I) :
    Real.sqrt (legMass (S t (qrow i)))≤1/ν := by
  refine (Real.sqrt_le_sqrt (physical_one_coefficient_mass hν unitSpring he hs _ ht)).trans ?_
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  have d : legMass (qrow i)=C i := by
    simpa only [legMass,dotProduct,pow_two] using site_record_variance hν he hs i
  rw [d,div_pow,one_pow]
  exact ((physical_hartree_self_consistent (n:=n) (M:=M) hν unitSpring he hs).1 i).2

/-- The full mixed row is estimated before taking absolute values
in the Hessian index. There is no sum of entrywise covariance bounds. -/
theorem force_residual_bounds {A : Quad} {K R : ℝ} (hk : 0≤K) (ha : PairBound A K)
    (hr : 0≤R) (gap : ForceGapBound W ν ε R) {t : ℝ} (ht : 0≤t) (i : I) :
    ‖forceMixedGap W ν ε A t i‖≤K*(R*(1/ν)) ∧
    ‖(forceGap W ν ε (S t (qrow i)) (S t (qrow i)):ℂ)‖≤R*(1/ν)*(1/ν) := by
  have l := force_position_length hν he hs ht i
  constructor
  · have u := ha (Pi.single (.inr i) 1)
      (fun b => (forceGap W ν ε (S t (qrow i)) (S t (e b)):ℂ))
    rw [single_length,mul_one] at u
    have v := force_gap_vector hν he hs hr gap ht (S t (qrow i))
    have a := u.trans (mul_le_mul_of_nonneg_left (v.trans
      (mul_le_mul_of_nonneg_left l hr)) hk)
    simpa [forceMixedGap,cPair,Pi.single_apply,ite_mul] using a
  · rw [Complex.norm_real,Real.norm_eq_abs]
    refine (gap _ _).trans ?_
    gcongr

end
end SlabHeat3D
