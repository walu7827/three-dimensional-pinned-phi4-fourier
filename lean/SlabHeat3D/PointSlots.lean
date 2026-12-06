import SlabHeat3D.MomentumHead
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory

variable {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ}

def pointSlot (t : Fin k → X) : SlotArray X k := fun u => if u=t then 1 else 0

theorem point_slot_eval (t : Fin k → X) (y : X → ℝ) : slotEval (pointSlot t) y=slotWeight y t := by
  simp [slotEval,slotPair,pointSlot,ite_mul]

theorem point_slot_expansion (a : SlotArray X k) : (∑ t,a t • pointSlot t)=a := by
  funext u
  simp [Finset.sum_apply,pointSlot,mul_ite]

open scoped Matrix
variable {n M d : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "Pol" => ParityPolynomial (Phase n M)

omit [NeZero M] in
theorem point_slot_momentum (i : I) (t : Fin d → J) :
    pointSlot (slotCons (.inr i) t)=momentumHead i (pointSlot t) := by
  funext u
  have w : u=slotCons (.inr i) t ↔ u 0=.inr i ∧ slotTail u=t := by
    constructor
    · rintro rfl
      simp
    · rintro ⟨e,r⟩
      rw [←e,←r]
      exact (Fin.cons_self_tail u).symm
  simp only [pointSlot,momentumHead,w]
  split_ifs <;> simp_all


end
end SlabHeat3D
