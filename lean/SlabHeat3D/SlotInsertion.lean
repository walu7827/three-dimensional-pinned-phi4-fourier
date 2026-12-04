import SlabHeat3D.MarkedSlots
import SlabHeat3D.CubicTensorBound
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

/-- Keep three new position slots first and preserve all remaining labels. -/
def slotCubic (A : Matrix I I ℝ) (a : SlotArray J (d+1)) (u w z : J) (t : Fin d → J) :=
  ∑ i, energyPositionRow A i u*energyPositionRow A i w*energyPositionRow A i z*
    a (slotCons (.inr i) t)

def slotInsert (A : Matrix I I ℝ) (a : SlotArray J (d+1)) (t : Fin (d+3) → J) :=
  slotCubic A a (t 0) (slotTail t 0) (slotTail (slotTail t) 0)
    (slotTail (slotTail (slotTail t)))

def slotRaise (A : Matrix I I ℝ) (a : SlotArray J (d+1)) (t : Fin (d+3) → J) :=
  -((d:ℝ)+1)*slotSym (slotInsert A (slotSym a)) t

theorem slot_raise_symmetric (A : Matrix I I ℝ) (a : SlotArray J (d+1)) :
    SlotSymmetric (slotRaise A a) := by
  intro p t
  unfold slotRaise
  rw [slot_sym_symmetric _ p t]

theorem slot_insert_cons (A : Matrix I I ℝ) (a : SlotArray J (d+1))
    (u w z : J) (t : Fin d → J) :
    slotInsert A a (slotCons u (slotCons w (slotCons z t)))=slotCubic A a u w z t := by
  simp [slotInsert]

theorem slot_triple_sum {X : Type*} [Fintype X] (f : (Fin (d+3) → X) → ℝ) :
    (∑ t, f t)=∑ t, ∑ z, ∑ w, ∑ u, f (slotCons u (slotCons w (slotCons z t))) := by
  rw [slot_sum_tail,slot_sum_tail,slot_sum_tail]

theorem slot_raise_eval (A : Matrix I I ℝ) (a : SlotArray J (d+1)) (y : J → ℝ) :
    slotEval (slotRaise A a) y= -((d:ℝ)+1)*slotEval (slotInsert A (slotSym a)) y := by
  rw [←slot_eval_sym (slotInsert A (slotSym a)) y]
  simp only [slotEval,slotPair,slotRaise,mul_assoc,Finset.mul_sum]


end
end SlabHeat3D
