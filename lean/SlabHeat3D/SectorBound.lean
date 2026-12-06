import SlabHeat3D.MomentumBlocks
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

variable [Fintype X]
local notation "Arr" => SlotArray (SlabCoord X)
variable {D : ∀ k,SlotArray (SlabCoord X) (k+1) → SlotArray (SlabCoord X) (k+1)}

def PositionSquareBound (T : Arr d → Arr d) (δ : ℝ) : Prop :=
  ∀ a,SlotSymmetric a → PositionOnly a → slotSq (T a)≤δ^2*slotSq a

theorem count_square_nonneg {w : ℕ → ℝ} (hw : ∀ k,0≤w k) (a : Arr d) :
    0≤countSquare w a := sum_nonneg fun _ _ => mul_nonneg (hw _) (sq_nonneg _)

theorem strip_weight_nonneg {w : ℕ → ℝ} (hw : ∀ k,0≤w k) (j : ℕ) :
    0≤stripWeight w j := div_nonneg (hw _) (by positivity)

private theorem countStep {a b : Arr (d+1)} (ha : SlotSymmetric a) (hb : SlotSymmetric b)
    {w : ℕ → ℝ} (hw : ∀ k,0≤w k) {δ : ℝ}
    (p : slotSq (positionPart a)≤δ^2*slotSq (positionPart b))
    (q : ∀ i : X,countSquare (stripWeight w) (fun t => a (slotCons (.inr i) t))≤
      δ^2*countSquare (stripWeight w) (fun t => b (slotCons (.inr i) t))) :
    countSquare w a≤δ^2*countSquare w b := by
  rw [count_square_split w ha,count_square_split w hb,mul_add,mul_left_comm (δ^2) (w 0),
    mul_left_comm (δ^2) ((d:ℝ)+1)]
  refine add_le_add (mul_le_mul_of_nonneg_left p (hw 0)) (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [Finset.mul_sum]
  exact sum_le_sum (fun i _ => q i)

/-- Any nonnegative weight on the number of momentum labels is allowed.
The same bound works in each sector and in their orthogonal sum. -/
theorem compatible_count_bound (h : MomentumCompatible D) {δ : ℝ}
    (p : ∀ k≤d,PositionSquareBound (D k) δ) {a : Arr (d+1)} (ha : SlotSymmetric a)
    (w : ℕ → ℝ) (hw : ∀ k,0≤w k) :
    countSquare w (D d a)≤δ^2*countSquare w a := by
  induction d generalizing w with
  | zero =>
    apply countStep (h.symm 0 a ha) ha hw
    · rw [position_part_commutes h ha]
      exact p 0 le_rfl _ (position_part_symmetric ha) (position_part_only a)
    · intro i
      have e : (fun t => D 0 a (slotCons (.inr i) t))=0 := funext (h.base a ha i)
      rw [e,show countSquare (stripWeight w) (0 : Arr 0)=0 by simp [countSquare] ]
      exact mul_nonneg (sq_nonneg _) (count_square_nonneg (strip_weight_nonneg hw) _)
  | succ d ih =>
    apply countStep (h.symm _ a ha) ha hw
    · rw [position_part_commutes h ha]
      exact p _ le_rfl _ (position_part_symmetric ha) (position_part_only a)
    · intro i
      simp_rw [h.step d a ha i]
      exact ih (fun k hk => p k (Nat.le_succ_of_le hk)) (slot_slice_symmetric ha _)
        _ (strip_weight_nonneg hw)

theorem compatible_square_bound (h : MomentumCompatible D) {δ : ℝ}
    (p : ∀ k≤d,PositionSquareBound (D k) δ) {a : Arr (d+1)} (ha : SlotSymmetric a) :
    slotSq (D d a)≤δ^2*slotSq a := by
  simpa only [count_square_one] using compatible_count_bound h p ha (fun _ => 1) (fun _ => zero_le_one)


end
end SlabHeat3D
