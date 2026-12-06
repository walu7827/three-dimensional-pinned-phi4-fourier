import SlabHeat3D.MarkedSlots
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false


variable {X : Type*} [Fintype X] {k : ℕ}

/-- None denotes a leg still in the new chart, some j a leg expanded
in the old chart. This uses each labelled position exactly once. -/
def ExpandsSlots (c : Fin k → X → ℝ) (f : (Fin k → Option X) → ℝ) : Prop :=
  ∀ i t (u : X → Fin k → Option X),t i=none → (∀ j,u j i=some j) →
    (∀ l,l≠i → ∀ j,t l=u j l) → f t=∑ j,c i j*f (u j)

theorem expand_slots (c : Fin k → X → ℝ) (f : (Fin k → Option X) → ℝ)
    (a : ExpandsSlots c f) :
    f (fun _ => none)=∑ t : Fin k → X,(∏ i,c i (t i))*f (fun i => some (t i)) := by
  induction k with
  | zero =>
    rw [Fintype.sum_unique]
    simp only [Fin.prod_univ_zero,one_mul]
    exact congrArg f (Subsingleton.elim _ _)
  | succ k ih =>
    let z := fun j : X => slotCons (some j) (fun _ : Fin k => none)
    have h := a 0 (fun _ => none) z rfl (fun j => slot_head_cons _ _)
      (by intro l hl j; cases l using Fin.cases <;> simp_all [z,slotCons])
    rw [h,slot_sum_head]
    apply Finset.sum_congr rfl
    intro j _
    let g := fun t : Fin k → Option X => f (slotCons (some j) t)
    have b : ExpandsSlots (fun i => c i.succ) g := by
      intro i t u ht hu eq
      apply a i.succ _ (fun x => slotCons (some j) (u x))
      · simp [slotCons,ht]
      · simp [slotCons,hu]
      · intro l hl x
        cases l using Fin.cases with
        | zero => simp
        | succ m =>
          have ne : m≠i := fun e => hl (congrArg Fin.succ e)
          simp [slotCons,eq m ne x]
    change c 0 j*g (fun _ => none)=_
    rw [ih _ g b,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    have e : (fun i => some (slotCons j t i))=slotCons (some j) (fun i => some (t i)) := by
      funext i
      cases i using Fin.cases <;> simp [slotCons]
    rw [Fin.prod_univ_succ,e]
    simp [g,slotCons,mul_assoc]

end
end SlabHeat3D
