import SlabHeat3D.HeadPairKernel
import SlabHeat3D.TwoPositionReturn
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

open scoped Matrix

theorem pair_read_square (A : Matrix X X ℝ) {L : ℝ} (hl : 0≤L)
    (h : ∀ z : X → ℝ,(∑ i,((A *ᵥ z) i)^2)≤L*∑ i,z i^2)
    (ht : ∀ z : X → ℝ,(∑ i,((Aᵀ *ᵥ z) i)^2)≤L*∑ i,z i^2)
    (b : SlotArray J (d+2)) :
    (∑ t,∑ i,(pairRead A b t i)^2)≤L^2*slotSq b := by
  unfold slotSq
  rw [two_slot_sum,Finset.mul_sum]
  apply sum_le_sum
  intro t _
  let f := fun y i => ∑ x,row A i x*b (twoCons x y t)
  have a (y : J) : (∑ i,(f y i)^2)≤L*∑ x,(b (twoCons x y t))^2 := by
    have e := h (fun i => b (twoCons (.inl i) y t))
    simp only [f,Fintype.sum_sum_type,energyPositionRow,Sum.elim_inl,Sum.elim_inr,zero_mul,
      Finset.sum_const_zero,add_zero]
    exact e.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)) hl)
  have q (i : X) : (pairRead A b t i)^2≤L*∑ y,(f y i)^2 := by
    have e : pairRead A b t i=∑ y,row A i y*f y i := by
      simp only [pairRead,f,Finset.mul_sum]
      apply sum_congr rfl
      intro y _
      apply sum_congr rfl
      intro x _
      ring
    rw [e]
    exact (sum_mul_sq_le_sq_mul_sq univ (row A i) (fun y => f y i)).trans
      (mul_le_mul_of_nonneg_right (position_row_sq A ht i) (sum_nonneg fun _ _ => sq_nonneg _))
  apply (sum_le_sum (fun i _ => q i)).trans
  rw [←Finset.mul_sum,Finset.sum_comm,sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hl
  rw [Finset.mul_sum]
  exact sum_le_sum (fun y _ => a y)

omit [DecidableEq X] in
theorem pair_read_same_site (A : Matrix X X ℝ) (b : SlotArray J (d+3)) :
    (∑ t,∑ i,(pairRead A b t i)^2)=sameSiteSq A b := by
  rw [slot_sum_tail]
  unfold sameSiteSq
  apply sum_congr rfl
  intro t _
  rw [Finset.sum_comm]
  rfl


end
end SlabHeat3D
