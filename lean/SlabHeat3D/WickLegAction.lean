import SlabHeat3D.WickDriftSplit
import SlabHeat3D.WickTranspose
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Matrix ContDiff Interval
variable {n M k : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "unitSpring" => (zero_le_one : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M hν unitSpring he hs
local notation "ρ" => referenceGibbs W
local notation "D" => energyDriftMatrix W

/-- Harmonic generator on every labelled Wick product in R13 (112). -/
theorem wick_leg_action (a : Fin k → J) (x : Ph) :
    wickDrift W (energyAppell W ρ a) x=
      ∑ h,∑ i,D (a h) i*energyAppell W ρ (Function.update a h i) x := by
  cases k with
  | zero =>
    rw [show energyAppell W ρ a=(fun _ => 1) from funext (harmonic_empty_appell hν unitSpring he hs a)]
    have z (j : J) : energyPartial W⁻¹ j (fun _ => (1:ℝ))=(fun _ => 0) := by funext y; simp [energyPartial]
    simp only [wickDrift,z]
    simp [energyPartial]
  | succ k =>
    letI := harmonic_probability (n:=n) (M:=M) hν unitSpring he hs
    let T := fun h => energyAppell W ρ (a ∘ pairedTail h)
    let w := fun j h => if a h=j then (1:ℝ) else 0
    have d (j : J) : energyPartial W⁻¹ j (energyAppell W ρ a)=
        fun y => ∑ h,w j h*T h y := funext (energy_appell_leg hν unitSpring he hs ρ a j)
    have e (j i : J) :
        energyChart W x i*energyPartial W⁻¹ j (energyAppell W ρ a) x-
        energyPartial W⁻¹ i (energyPartial W⁻¹ j (energyAppell W ρ a)) x=
        ∑ h,w j h*energyAppell W ρ (Function.update a h i) x := by
      rw [d,show energyPartial W⁻¹ i (fun y => ∑ h,w j h*T h y) x=
          ∑ h,w j h*energyPartial W⁻¹ i (T h) x from
            trial_sum_direction univ (w j) (a:=T) (fun _ => energy_appell_growth _ _ _) x _,
        mul_sum,←sum_sub_distrib]
      refine sum_congr rfl fun h _ => ?_
      rw [←harmonic_insertion hν he hs a h i x]
      dsimp only [T]
      ring
    simp only [wickDrift,e,mul_sum]
    rw [sum_comm]
    simp_rw [sum_comm (s:=Finset.univ (α:=J)) (t:=Finset.univ (α:=Fin (k+1)))]
    simp only [w,ite_mul,one_mul,zero_mul,mul_ite,mul_zero,sum_ite_eq,Finset.mem_univ,if_true]

end
end SlabHeat3D
