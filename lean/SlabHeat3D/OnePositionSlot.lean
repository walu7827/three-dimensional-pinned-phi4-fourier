import SlabHeat3D.TrialGramResidual
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
open scoped Matrix
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "Ph" => Phase n M
local notation "Conf" => Field n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "G" => gibbs n M ν g ε
local notation "K" => hartreeMatrix ν g 0 (0 : Field n M)
local notation "J" => SlabCoord (Site n M)
local notation "V" => slabVolume n M

private theorem sum_one_slot {X : Type*} [Fintype X] (f : (Fin 1 → X) → ℝ) :
    (∑ t,f t)=∑ a,f (fun _ => a) := by
  let e : X ≃ (Fin 1 → X) :=
    { toFun := fun a _ => a
      invFun := fun t => t 0
      left_inv := fun _ => rfl
      right_inv := fun t => funext fun j => congrArg t (Subsingleton.elim 0 j) }
  exact (Equiv.sum_comp e f).symm

def onePositionVector (a : SlotArray J 1) : Conf := fun i => a (fun _ => .inl i)

theorem one_position_top (U : Matrix I I ℝ) (a : SlotArray J 1) (q : Conf) :
    positionTop U a q=onePositionVector a ⬝ᵥ (U *ᵥ q) := by
  unfold positionTop energySlots slotEval slotPair
  rw [sum_one_slot,Fintype.sum_sum_type]
  simp [slotWeight,energyChart,onePositionVector,dotProduct]

theorem one_position_metric (a : SlotArray J 1) (ha : PositionOnly a) :
    slotMetric V a a=(∑ i,onePositionVector a i^2)/V := by
  have hz (i : I) : a (fun _ => .inr i)=0 := ha _ (by simp [momentumCount,momentumFlag])
  unfold slotMetric slotPair
  rw [sum_one_slot,Fintype.sum_sum_type]
  simp [hz,onePositionVector,sq]

theorem one_position_target (A : Matrix I I ℝ) (κ : ℝ) (a : SlotArray J (0+1)) :
    positionTarget A κ a=slotMetric V a a := by
  simp [positionTarget,positionPairTerm]


end
end SlabHeat3D
