import SlabHeat3D.HeadPairKernel
import SlabHeat3D.PairAction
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

theorem head_pair_form (A : Matrix X X ℝ) (a b : SlotArray J (d+2)) :
    legPairing A a b 0 (Fin.succ 0)=∑ t,∑ i,pairRead A a t i*pairRead A b t i := by
  unfold legPairing
  simp_rw [←Finset.mul_sum]
  rw [two_slot_sum]
  simp_rw [head_pair_apply,Finset.mul_sum]
  apply sum_congr rfl
  intro t _
  simp only [pairRead,Finset.sum_mul]
  rw [Finset.sum_comm (s:=univ (α:=X))]
  apply sum_congr rfl
  intro y _
  rw [Finset.sum_comm (s:=univ (α:=X))]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro i _
  ring

private theorem exchangeFour {Y Z : Type*} [Fintype Y] [Fintype Z] (f : Y → Y → Z → Z → ℝ) :
    (∑ t,∑ u,∑ r,∑ s,f t u r s)=∑ r,∑ s,∑ t,∑ u,f t u r s := by
  simp_rw [Finset.sum_comm (s:=univ (α:=Y)) (t:=univ (α:=Z))]

theorem pair_action_sum (A : Matrix X X ℝ) (a b : SlotArray J d) :
    slotPair a (pairAction A b)=(∑ r,∑ s,legPairing A a b r s)/2 := by
  simp only [slotPair,pairAction,pairKernel,legPairing,div_mul_eq_mul_div,←mul_div_assoc,
    Finset.sum_mul,Finset.mul_sum,Finset.sum_div]
  exact exchangeFour (fun t u r s => a t*(pairLeg A r s t u*b u)/2)

theorem pair_action_form (A : Matrix X X ℝ) {a b : SlotArray J (d+2)}
    (ha : SlotSymmetric a) (hb : SlotSymmetric b) :
    slotPair a (pairAction A b)=
      (((d:ℝ)+2)*((d:ℝ)+1)/2)*(∑ t,∑ i,pairRead A a t i*pairRead A b t i) := by
  rw [pair_action_sum,leg_pairing_sum A ha hb,head_pair_form]
  ring

theorem pair_action_positive (A : Matrix X X ℝ) {a : SlotArray J (d+2)} (ha : SlotSymmetric a) :
    0≤slotPair a (pairAction A a) := by
  rw [pair_action_form A ha ha]
  simp only [←sq]
  positivity


end
end SlabHeat3D
