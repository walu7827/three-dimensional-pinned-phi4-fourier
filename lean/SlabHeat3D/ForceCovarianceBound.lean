import SlabHeat3D.ForceStaticRows
import SlabHeat3D.ForceTimeBound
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

def forceGapCost (ν : ℝ) := (1/ν)*forceStaticCost ν*forwardCost ν 1

theorem force_gap_cost_nonneg (hν : 0<ν) : 0≤forceGapCost ν := by
  unfold forceGapCost forceStaticCost forwardCost
  positivity

/-- R10 (84), the covariance estimate needed in R13. One ε comes
from the physical score and the second from the summed interpolation.
Both energy chart conversions are uniform in the slab. -/
theorem force_covariance_bound : ForceGapBound W ν ε (forceGapCost ν*ε^2) := by
  intro p q
  have sub (z : J → ℝ) : legMass (fun i => z (.inl i))≤legMass z := by
    unfold legMass
    rw [Fintype.sum_sum_type (f:=fun a => z a^2)]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)
  have a : legLength (D p).1≤(1/ν)*legLength p := by
    apply leg_length_bound (by positivity)
    rw [div_pow,one_pow]
    exact (physical_energy_inverse_root_bound hν unitSpring he hs (fun i => p (.inl i))).trans
      (mul_le_mul_of_nonneg_left (sub p) (by positivity))
  let y := W *ᵥ (fun i => q (.inl i))
  have f : 0≤forwardCost ν 1 := zero_le_one.trans (forward_cost_one unitSpring)
  have b : legLength y≤forwardCost ν 1*legLength q :=
    leg_length_bound f ((forward_root_bound hν unitSpring he hs _).trans
      (mul_le_mul_of_nonneg_left (sub q) (sq_nonneg _)))
  have s : 0≤ε*forceStaticCost ν := mul_nonneg he (abs_nonneg _)
  have c : legLength (Matrix.of (forceStaticDifference W C ν ε) *ᵥ y)≤
      ε*forceStaticCost ν*legLength y :=
    leg_length_bound s (force_static_operator hν he hs y)
  rw [force_gap_ward hν he hs,abs_mul,abs_neg,abs_of_nonneg he]
  refine (mul_le_mul_of_nonneg_left ((abs_leg_dot_le _ _).trans
    (mul_le_mul a (c.trans (mul_le_mul_of_nonneg_left b s)) (Real.sqrt_nonneg _)
      (by unfold legLength; positivity))) he).trans_eq ?_
  unfold forceGapCost legLength
  ring

end
end SlabHeat3D
