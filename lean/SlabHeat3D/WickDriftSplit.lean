import SlabHeat3D.WickBathTrace
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Matrix ContDiff Interval
variable {n M k : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "Ph" => Phase n M
local notation "Mat" => Matrix I I ℝ
local notation "TG" => Function.HasTemperateGrowth
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "unitSpring" => (by norm_num : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M hν unitSpring he hs
local notation "C" => hartreeProfile n M hν unitSpring he hs
local notation "D" => energyDriftMatrix W

/-- The harmonic differential expression in energy coordinates. -/
def wickDrift (V : Mat) (f : Ph → ℝ) (x : Ph) :=
  ∑ j,∑ i,energyDriftMatrix V j i*(energyChart V x i*energyPartial V⁻¹ j f x-
    energyPartial V⁻¹ i (energyPartial V⁻¹ j f) x)

theorem wick_drift_split {f : Ph → ℝ} (hf : TG f) (x : Ph) :
    generator ν 1 ε 0 f x=wickDrift W f x+
      ε*∑ s,(3*C s*x.1 s-x.1 s^3)*momentumD s f x := by
  rw [generator_from_slabDrift,←energy_linear_expansion W W⁻¹
    (physical_energy_root_inverse hν unitSpring he hs).1,physical_hartree_drift_split hν unitSpring he hs,
    ←energy_drift_matrix_action]
  simp only [zero_div,add_zero,sub_zero,one_mul,wickDrift,Pi.sub_apply,mul_sub,
    sum_sub_distrib,wick_bath_trace hν he hs hf]
  change ((∑ j,energyPartial W⁻¹ j f x*(D *ᵥ energyChart W x) j)-
    (∑ j,energyPartial W⁻¹ j f x*Sum.elim (fun _ => 0)
      (fun i => ε*x.1 i^3-ε*(3*C i*x.1 i)) j))+_=_
  have e : (∑ j,energyPartial W⁻¹ j f x*(D *ᵥ energyChart W x) j)=
      ∑ j,∑ i,D j i*(energyChart W x i*energyPartial W⁻¹ j f x) := by
    simp only [Matrix.mulVec,dotProduct,mul_sum]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
  rw [e,Fintype.sum_sum_type (fun j => energyPartial W⁻¹ j f x*Sum.elim
    (fun _ => 0) (fun i => ε*x.1 i^3-ε*(3*C i*x.1 i)) j)]
  simp only [Sum.elim_inl,Sum.elim_inr,mul_zero,sum_const_zero,zero_add,
    ←energy_momentum_partial hν unitSpring he hs]
  have q : (∑ s,momentumD s f x*(ε*x.1 s^3-ε*(3*C s*x.1 s)))=
      -(ε*∑ s,(3*C s*x.1 s-x.1 s^3)*momentumD s f x) := by
    rw [mul_sum,←sum_neg_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [q]
  ring

end
end SlabHeat3D
