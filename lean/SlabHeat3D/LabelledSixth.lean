import SlabHeat3D.FourLabelRows
namespace SlabHeat3D
open Finset MeasureTheory Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Topology NNReal ComplexConjugate
open Filter
open scoped Matrix
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
local notation "Site₀" => Site n M
local notation "Quad" => J → J → ℂ

/-- R15 (130) before final symmetrization. The differentiated row contributes
its momentum entry at l. The other three rows accompany the three copies of e_l. -/
def labelledSixth (V : Mat) (H : Quad) (t : ℝ) : ComplexSlots J 6 :=
  ∑ i,∑ l,∑ d : Fin 4,
    fourLabelRows V H t i d (.inr l) • attachThree (energyPositionRow V⁻¹ l)
      (rowTensor (fun r : Fin 3 => fourLabelRows V H t i (Equiv.swap 0 d r.succ)))

/-- Coefficient identity for (130). Both minus signs are included. -/
theorem labelled_sixth_eq (V : Mat) {H : Quad} (h : ∀ a b,H a b=H b a) (t : ℝ) :
    complexRaise V⁻¹ (propagateSlots V t (complexRaise V⁻¹ (halfSlots H)))=
      symSlots (labelledSixth V H t) := by
  rw [first_label_rise _ h,propagate_negative,propagate_sym_slots,propagate_sum]
  simp_rw [propagate_four_rows]
  change complexRaiseMap V⁻¹ (-_) = _
  rw [map_neg]
  change -complexRaise V⁻¹ (symSlots _) = _
  rw [raise_sym_slots]
  change -complexRaiseMap V⁻¹ (∑ i,rowTensor (fourLabelRows V H t i)) = _
  rw [map_sum]
  have r (i : Site₀) : complexRaiseMap V⁻¹ (rowTensor (fourLabelRows V H t i))=
      -symSlots (∑ l,∑ d : Fin 4,
        fourLabelRows V H t i d (.inr l) • attachThree (energyPositionRow V⁻¹ l)
          (rowTensor (fun j : Fin 3 => fourLabelRows V H t i (Equiv.swap 0 d j.succ)))) := by
    change complexRaise V⁻¹ _ = _
    rw [raise_labelled]
    simp only [slice_row_tensor,attach_smul]
  simp only [r,sum_neg_distrib,neg_neg,labelledSixth,sym_slots_sum]

end
end SlabHeat3D
