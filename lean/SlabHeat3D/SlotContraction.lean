import SlabHeat3D.SlotFactorial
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

def slotContract (A : Matrix I I ℝ) (b : SlotArray J (d+3)) (i : I) (t : Fin d → J) :=
  ∑ z, ∑ w, ∑ u, energyPositionRow A i u*energyPositionRow A i w*energyPositionRow A i z*
    b (slotCons u (slotCons w (slotCons z t)))

def slotReturnColumn (A : Matrix I I ℝ) (b : SlotArray J (d+3)) (t : Fin (d+1) → J) :=
  Sum.elim (fun _ => 0) (fun i => slotContract A b i (slotTail t)) (t 0)

theorem slot_pair_comm {X : Type*} [Fintype X] (a b : SlotArray X d) :
    slotPair a b=slotPair b a :=
  sum_congr rfl (fun _ _ => mul_comm _ _)

theorem slot_insert_adjoint (A : Matrix I I ℝ) (a : SlotArray J (d+1)) (b : SlotArray J (d+3)) :
    slotPair (slotInsert A a) b=slotPair a (slotReturnColumn A b) := by
  unfold slotPair
  rw [slot_triple_sum,slot_sum_tail (f:=fun t => a t*slotReturnColumn A b t)]
  refine sum_congr rfl (fun t _ => ?_)
  simp only [slot_insert_cons,slotCubic,Finset.sum_mul]
  simp_rw [Finset.sum_comm (s:=univ (α:=J)) (t:=univ (α:=I))]
  rw [Fintype.sum_sum_type]
  simp only [slotReturnColumn,slot_head_cons,slot_tail_cons,Sum.elim_inl,Sum.elim_inr,
    mul_zero,sum_const_zero,zero_add,slotContract,Finset.mul_sum]
  iterate 4 apply sum_congr rfl; intro _ _
  ring

def slotAdjoint (A : Matrix I I ℝ) (b : SlotArray J (d+3)) (t : Fin (d+1) → J) :=
  -(((d:ℝ)+1)*(d+2:ℝ)*(d+3:ℝ))*slotSym (slotReturnColumn A b) t

theorem slot_adjoint_symmetric (A : Matrix I I ℝ) (b : SlotArray J (d+3)) :
    SlotSymmetric (slotAdjoint A b) := by
  intro p t
  unfold slotAdjoint
  rw [slot_sym_symmetric _ p t]

theorem slot_metric_adjoint (A : Matrix I I ℝ) (V : ℝ)
    {a : SlotArray J (d+1)} {b : SlotArray J (d+3)}
    (ha : SlotSymmetric a) (hb : SlotSymmetric b) :
    slotMetric V (slotRaise A a) b=slotMetric V a (slotAdjoint A b) := by
  have l : slotPair (slotRaise A a) b= -((d:ℝ)+1)*slotPair a (slotReturnColumn A b) := by
    rw [←slot_insert_adjoint,←slot_pair_sym (slotInsert A a) hb]
    simp only [slotPair,slotRaise,slot_sym_fixed ha,mul_assoc,Finset.mul_sum]
  have r : slotPair a (slotAdjoint A b)=
      -(((d:ℝ)+1)*(d+2:ℝ)*(d+3:ℝ))*slotPair a (slotReturnColumn A b) := by
    rw [slot_pair_comm,slot_pair_comm a,←slot_pair_sym (slotReturnColumn A b) ha]
    simp only [slotPair,slotAdjoint,mul_assoc,Finset.mul_sum]
  rw [slotMetric,slotMetric,l,r,slot_factorial_ratio]
  ring

end
end SlabHeat3D
