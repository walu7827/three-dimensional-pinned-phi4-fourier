import SlabHeat3D.SlotInsertion
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
open scoped Matrix
variable {I : Type*} [Fintype I] {d : ℕ}
local notation "J" => SlabCoord I

theorem slot_insert_eval (A : Matrix I I ℝ) (a : SlotArray J (d+1)) (y : J → ℝ) :
    slotEval (slotInsert A a) y=
      ∑ i, (energyPositionRow A i ⬝ᵥ y)^3*(∑ t, a (slotCons (.inr i) t)*slotWeight y t) := by
  unfold slotEval slotPair
  rw [slot_triple_sum]
  simp_rw [slot_insert_cons,slot_weight_cons,slotCubic,Finset.sum_mul]
  simp_rw [Finset.sum_comm (s:=univ (α:=J)) (t:=univ (α:=I)),
    Finset.sum_comm (s:=univ (α:=Fin d → J)) (t:=univ (α:=I))]
  refine sum_congr rfl (fun i _ => ?_)
  let p := fun b => energyPositionRow A i b*y b
  change _=(∑ b, p b)^3*_
  rw [pow_succ,pow_two]
  simp only [Finset.mul_sum,Finset.sum_mul]
  iterate 4 apply Finset.sum_congr rfl; intro _ _
  dsimp only [p]
  ring


end
end SlabHeat3D
