import SlabHeat3D.PairLegSlice
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
variable {X : Type*} {d : ℕ}
local notation "J" => SlabCoord X

variable [Fintype X] [DecidableEq X]
local notation "row" => energyPositionRow

def pairAction (A : Matrix X X ℝ) (b : SlotArray J d) (t : Fin d → J) :=
  ∑ u,pairKernel A t u*b u

theorem pair_action_symmetric (A : Matrix X X ℝ) {b : SlotArray J d} (hb : SlotSymmetric b) :
    SlotSymmetric (pairAction A b) := by
  intro p t
  unfold pairAction
  rw [←Equiv.sum_comp (slotPerm p) (fun u => pairKernel A (slotPerm p t) u*b u)]
  simp_rw [pair_kernel_perm,hb p]

theorem pair_action_exchange (A : Matrix X X ℝ) (a b : SlotArray J d) :
    slotPair a (pairAction A b)=slotPair b (pairAction A a) := by
  simp only [slotPair,pairAction,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro t _
  rw [pair_kernel_exchange A t u]
  ring

theorem pair_action_slice (A : Matrix X X ℝ) (b : SlotArray J (d+1)) (i : X) (t : Fin d → J) :
    pairAction A b (slotCons (.inr i) t)=pairAction A (fun u => b (slotCons (.inr i) u)) t := by
  unfold pairAction
  rw [slot_sum_tail]
  simp [pair_kernel_momentum,ite_mul]

theorem pair_action_linear_degree (A : Matrix X X ℝ) (b : SlotArray J 1) : pairAction A b=0 := by
  funext t
  simp [pairAction,pairKernel,pairLeg]

theorem pair_action_compatible (A : Matrix X X ℝ) :
    MomentumCompatible (X:=X) (fun _ => pairAction A) where
  symm _ _ := pair_action_symmetric A
  exchange _ a b _ _ := pair_action_exchange A a b
  zero _ := by funext t; simp [pairAction]
  base a _ i t := by rw [pair_action_linear_degree,Pi.zero_apply]
  step _ a _ := pair_action_slice A a


end
end SlabHeat3D
