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
variable {I : Type*} [Fintype I] [DecidableEq I] {d : ℕ}
local notation "J" => SlabCoord I

/-- Apply the original cubic column estimate to each fixed tail.
Replicating the same row on both sides cancels its multiplicity. -/
theorem slot_column_bound [Nonempty I] (A : Matrix I I ℝ) {L : ℝ} (hL : 0≤L)
    (hA : ∀ z : I → ℝ, (∑ i, ((Aᵀ *ᵥ z) i)^2)≤L*∑ i, z i^2)
    (a : SlotArray J (d+1)) (t : Fin d → J) :
    (∑ z, ∑ w, ∑ u, (slotCubic A a u w z t)^2)≤L^3*(∑ b, a (slotCons b t)^2) := by
  let C : Matrix J J ℝ := fun _ b => a (slotCons b t)
  have h := cubic_tensor_slot_bound A hL hA C
  unfold quarticCoeffSq quadraticCoeffSq at h
  simp only [Fintype.sum_prod_type_right,cubicTensorSlot,C] at h
  have c : 0<(Fintype.card J:ℝ) := by exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_left _ c
  rw [mul_left_comm]
  simpa only [sum_const,card_univ,nsmul_eq_mul,slotCubic] using h

theorem slot_insert_bound [Nonempty I] (A : Matrix I I ℝ) {L : ℝ} (hL : 0≤L)
    (hA : ∀ z : I → ℝ, (∑ i, ((Aᵀ *ᵥ z) i)^2)≤L*∑ i, z i^2)
    (a : SlotArray J (d+1)) :
    slotSq (slotInsert A a)≤L^3*slotSq a := by
  unfold slotSq
  rw [slot_triple_sum,slot_sum_tail (f:=fun t => (a t)^2),Finset.mul_sum]
  simp_rw [slot_insert_cons]
  exact sum_le_sum fun t _ => slot_column_bound A hL hA a t

theorem slot_raise_bound [Nonempty I] (A : Matrix I I ℝ) {L : ℝ} (hL : 0≤L)
    (hA : ∀ z : I → ℝ, (∑ i, ((Aᵀ *ᵥ z) i)^2)≤L*∑ i, z i^2)
    (a : SlotArray J (d+1)) :
    slotSq (slotRaise A a)≤((d:ℝ)+1)^2*L^3*slotSq a := by
  have h := (slot_sym_contract (slotInsert A (slotSym a))).trans
    ((slot_insert_bound A hL hA (slotSym a)).trans
      (mul_le_mul_of_nonneg_left (slot_sym_contract a) (pow_nonneg hL _)))
  rw [mul_assoc]
  simpa only [slotSq,slotRaise,mul_pow,neg_sq,←Finset.mul_sum] using
    mul_le_mul_of_nonneg_left h (sq_nonneg ((d:ℝ)+1))


end
end SlabHeat3D
