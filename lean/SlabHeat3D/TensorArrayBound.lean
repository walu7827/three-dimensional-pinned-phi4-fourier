import SlabHeat3D.VariationOperators
import SlabHeat3D.MarkedSlots
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false


variable {X : Type*} [Fintype X] {k : ℕ}

def tensorEntry (A : X → X → ℝ) (a b : Fin k → X) := ∏ i,A (a i) (b i)

omit [Fintype X] in
theorem tensor_entry_cons (A : X → X → ℝ) (i j : X) (a b : Fin k → X) :
    tensorEntry A (slotCons i a) (slotCons j b)=A i j*tensorEntry A a b := by
  unfold tensorEntry
  rw [Fin.prod_univ_succ]
  simp [slotCons]

/-- Apply the tail transform for each input head, then the head
transform for each output tail. Neither sum costs a dimension factor. -/
theorem tensor_array_bound (A : X → X → ℝ) {D : ℝ} (h : ArrayOperatorBound A D) (k : ℕ) :
    ArrayOperatorBound (tensorEntry (k:=k) A) (D^k) := by
  induction k with
  | zero =>
    intro x
    simp [tensorEntry]
  | succ k ih =>
    intro x
    let y := fun (j : X) (a : Fin k → X) => ∑ b,tensorEntry A a b*x (slotCons j b)
    have e (i : X) (a : Fin k → X) :
        (∑ t,tensorEntry A (slotCons i a) t*x t)=∑ j,A i j*y j a := by
      rw [slot_sum_head]
      simp only [tensor_entry_cons,y,Finset.mul_sum,mul_assoc]
    rw [slot_sum_tail]
    simp_rw [e]
    calc
      _≤∑ a,D^2*∑ j,y j a^2 := Finset.sum_le_sum (fun a _ => h (fun j => y j a))
      _=D^2*∑ j,∑ a,y j a^2 := by rw [←Finset.mul_sum,Finset.sum_comm]
      _≤D^2*∑ j,(D^k)^2*∑ b,x (slotCons j b)^2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => ih (fun b => x (slotCons j b)))) (sq_nonneg _)
      _=_ := by
        rw [←Finset.mul_sum,slot_sum_head (fun t => x t^2),pow_succ]
        ring

end
end SlabHeat3D
