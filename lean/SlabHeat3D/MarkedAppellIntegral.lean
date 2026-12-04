import SlabHeat3D.HarmonicMoments
import SlabHeat3D.HarmonicInsertion
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false


variable {α : Type*} [DecidableEq α] {Ω : Type*} [MeasurableSpace Ω]
    (m : Measure Ω) (F : α → Ω → ℝ) {i : α} {s : Finset α}

/-- The connected block with one distinguished observable is its
pairing against the normalized generating polynomial on the other
labels. This is the finite coefficient identity of R15 §3. -/
theorem marked_appell_integral (hi : i ∉ s)
    (int : ∀ b,Integrable (fun x => F i x*labelProduct F x b) m) :
    jointCumulant m F (insert i s)=(∫ x,F i x*appellCoefficient m F s x ∂m) := by
  rw [jointCumulant,inserted_label_cumulant _ hi,subsetProduct]
  let r := reciprocalMoment (labelMoment m F)
  simp only [appellCoefficient,subsetProduct,mul_sum,←mul_assoc]
  rw [integral_finset_sum _ (fun b _ => (int b).mul_const (r (s\b)))]
  apply sum_congr rfl
  intro b hb
  have ne : i ∉ b := fun h => hi (mem_powerset.mp hb h)
  rw [integral_mul_const,labelMoment]
  simp only [prod_insert ne,labelProduct,r]

variable {n M : ℕ}

theorem quartic_appell_integral (c : Field n M) (m : Measure (Phase n M))
    [IsProbabilityMeasure m] (F : α → Phase n M → ℝ) (s : Finset α) (i : Site n M)
    (int : ∀ b,Integrable (fun x => quarticInsertion c i x*
      labelProduct (withInsertions c F) x b) m) :
    insertedOnce c m F s i=(∫ x,quarticInsertion c i x*appellCoefficient m F s x ∂m) := by
  have ne : Sum.inr (Sum.inl i) ∉ originalLabels (Site n M) s := by simp [originalLabels]
  rw [insertedOnce,marked_appell_integral _ _ ne int]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  simp only [originalLabels,appell_map]
  rfl

end
end SlabHeat3D
