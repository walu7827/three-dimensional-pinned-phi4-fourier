import SlabHeat3D.LabelLinearity
import SlabHeat3D.SlotExpansion
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {α X : Type*} [DecidableEq α] [Fintype X] {i : α} {c : X → ℝ}

variable {Ω : Type*} (F : α → Ω → ℝ) (G : X → α → Ω → ℝ)
    (atMark : ∀ x,F i x=∑ j,c j*G j i x)
    (away : ∀ l,l≠i → ∀ j,F l=G j l)
include atMark away

theorem split_label_monomial (x : Ω) :
    SplitsLabel i c (labelProduct F x) (fun j => labelProduct (G j) x) := by
  constructor
  · intro b hi
    unfold labelProduct
    rw [←Finset.prod_erase_mul _ _ hi,atMark,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have e : (∏ l ∈ b.erase i,F l x)=∏ l ∈ b.erase i,G j l x :=
      Finset.prod_congr rfl (fun l hl => congrFun (away l (mem_erase.mp hl).1 j) x)
    dsimp only
    rw [e,←Finset.prod_erase_mul _ (fun l => G j l x) hi]
    ring
  · intro b hi j
    exact Finset.prod_congr rfl (fun l hl =>
      congrFun (away l (fun e => hi (e ▸ hl)) j) x)

variable [MeasurableSpace Ω] (ρ : Measure Ω)
    (int : ∀ j b,Integrable (fun x => labelProduct (G j) x b) ρ)
include int

theorem split_label_moment :
    SplitsLabel i c (labelMoment ρ F) (fun j => labelMoment ρ (G j)) := by
  constructor
  · intro b hi
    change (∫ x,labelProduct F x b ∂ρ)=_
    simp_rw [fun x => (split_label_monomial F G atMark away x).1 b hi]
    rw [integral_finset_sum _ (fun j _ => (int j b).const_mul _)]
    simp only [integral_const_mul,labelProduct,labelMoment]
  · intro b hi j
    exact integral_congr_ae (Filter.Eventually.of_forall
      (fun x => (split_label_monomial F G atMark away x).2 b hi j))

/-- The numerator and the reciprocal both carry the same labels.
In every subset product the marked occurrence is on just one side. -/
theorem appell_one_label (b : Finset α) (hi : i ∈ b) (x : Ω) :
    appellCoefficient ρ F b x=∑ j,c j*appellCoefficient ρ (G j) b x :=
  (split_subset_product (split_label_monomial F G atMark away x)
    (split_reciprocal_moment (split_label_moment F G atMark away ρ int))).1 b hi

end
end SlabHeat3D
