import SlabHeat3D.LinearPositionTrial
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory

variable {X : Type*} [Fintype X] {d : ℕ}
local notation "Arr" => SlotArray (SlabCoord X)
variable {D : ∀ k,SlotArray (SlabCoord X) (k+1) → SlotArray (SlabCoord X) (k+1)}

/-- At most one position label is present on the support. All momentum
multiplicities are allowed. -/
def AtMostOnePosition (a : Arr (d+1)) : Prop := ∀ t,momentumCount t<d → a t=0

theorem one_position_count_bound (h : MomentumCompatible D) {δ : ℝ}
    (p : PositionSquareBound (D 0) δ) {a : Arr (d+1)} (ha : SlotSymmetric a)
    (pa : AtMostOnePosition a) (w : ℕ → ℝ) (hw : ∀ k,0≤w k) :
    countSquare w (D d a)≤δ^2*countSquare w a := by
  induction d generalizing w with
  | zero =>
    apply compatible_count_bound h _ ha w hw
    intro k hk
    obtain rfl := Nat.eq_zero_of_le_zero hk
    exact p
  | succ d ih =>
    have e : positionPart a=0 := by
      funext t
      by_cases ht : momentumCount t=0
      · simp [positionPart,ht,pa t (by omega)]
      · simp [positionPart,ht]
    rw [count_square_split w (h.symm _ a ha),count_square_split w ha,
      position_part_commutes h ha,e,h.zero]
    simp [slotSq]
    rw [mul_left_comm (δ^2),Finset.mul_sum (a:=δ^2)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum
    intro i _
    simp_rw [h.step d a ha i]
    apply ih (slot_slice_symmetric ha _) _ _ (strip_weight_nonneg hw)
    intro t ht
    exact pa _ (by rw [momentum_count_cons]; omega)

theorem single_position_metric_bound (h : MomentumCompatible D) {V δ : ℝ}
    (hv : 0<V) (hd : 0≤δ) (p : PositionPairBound V (D 0) δ)
    (a b : Arr (d+1)) (hb : SlotSymmetric b) (pb : AtMostOnePosition b) :
    |slotMetric V a (D d b)|≤δ*slotSize V a*slotSize V b := by
  have t := one_position_count_bound h (compatible_position_square h hv hd p)
    hb pb (fun _ => 1) (fun _ => zero_le_one)
  simp only [count_square_one] at t
  have r := (slot_size_le_iff hv hd _ _).mpr t
  exact (slot_metric_abs hv _ _).trans ((mul_le_mul_of_nonneg_left r
    (show 0≤slotSize V a from Real.sqrt_nonneg _)).trans_eq (by ring))


end
end SlabHeat3D
