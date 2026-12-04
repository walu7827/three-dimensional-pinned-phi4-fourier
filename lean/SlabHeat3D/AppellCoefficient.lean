import SlabHeat3D.CrossLog
import SlabHeat3D.StaticCumulant
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {α : Type*} [DecidableEq α] {s : Finset α}
local infixl:70 " ⋆ₛ " => subsetProduct
variable {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) (F : α → Ω → ℝ)

def labelProduct (x : Ω) (b : Finset α) := ∏ i ∈ b,F i x

/-- R15 §3. The mixed labelled coefficient of exp(t·Z)/μ(exp(t·Z)).
Distinct labels can carry the same observable. The subset product
implements the product rule with its full multiplicities. -/
def appellCoefficient (s : Finset α) (x : Ω) :=
  (labelProduct F x ⋆ₛ reciprocalMoment (labelMoment ρ F)) s

omit [MeasurableSpace Ω] in
theorem split_label_product (A : Finset α) (x : Ω) :
    splitMoments A (labelProduct F x)=labelProduct F x := by
  funext b
  have d : Disjoint (b ∩ A) (b\A) :=
    Finset.disjoint_left.mpr (fun _ hi hj => (mem_sdiff.mp hj).2 (mem_inter.mp hi).2)
  have u : (b ∩ A) ∪ (b\A)=b := by ext; simp only [mem_union,mem_inter,mem_sdiff]; tauto
  unfold splitMoments labelProduct
  rw [←Finset.prod_union d,u]

theorem integrate_label_series (hf : ∀ b,Integrable (fun x => labelProduct F x b) ρ)
    (g : Finset α → ℝ) (s : Finset α) :
    Integrable (fun x => (labelProduct F x ⋆ₛ g) s) ρ ∧
    (∫ x,(labelProduct F x ⋆ₛ g) s ∂ρ)=(labelMoment ρ F ⋆ₛ g) s := by
  unfold subsetProduct
  refine ⟨integrable_finset_sum _ (fun b _ => (hf b).mul_const _),?_⟩
  rw [integral_finset_sum _ (fun b _ => (hf b).mul_const _)]
  simp only [integral_mul_const,labelMoment,labelProduct]

variable [IsProbabilityMeasure ρ]

theorem appell_normalization (x : Ω) :
    (fun b => appellCoefficient ρ F b x) ⋆ₛ labelMoment ρ F=labelProduct F x := by
  change (labelProduct F x ⋆ₛ reciprocalMoment (labelMoment ρ F)) ⋆ₛ _=_
  rw [subset_product_assoc,subset_product_comm (reciprocalMoment _),
    reciprocal_moment_identity _ (by simp [labelMoment]),subset_product_unit]

theorem appell_centered (hf : ∀ b,Integrable (fun x => labelProduct F x b) ρ)
    (hs : s.Nonempty) :
    Integrable (appellCoefficient ρ F s) ρ ∧ (∫ x,appellCoefficient ρ F s x ∂ρ)=0 := by
  have a := integrate_label_series ρ F hf (reciprocalMoment (labelMoment ρ F)) s
  rw [reciprocal_moment_identity _ (by simp [labelMoment]),emptyCoefficient,if_neg hs.ne_empty] at a
  exact a

theorem appell_product (A s : Finset α) (x : Ω) :
    appellCoefficient ρ F (s ∩ A) x*appellCoefficient ρ F (s\A) x=
      (labelProduct F x ⋆ₛ reciprocalMoment (splitMoments A (labelMoment ρ F))) s := by
  change splitMoments A (labelProduct F x ⋆ₛ reciprocalMoment (labelMoment ρ F)) s=_
  rw [←split_product,split_label_product,split_reciprocal _ _ (by simp [labelMoment])]

/-- R15 §3, R21 §2 step 3. For two positive orders this Gram entry
is the covariance by appell_centered. No limit in rank is taken. -/
theorem appell_gram_expansion (hf : ∀ b,Integrable (fun x => labelProduct F x b) ρ)
    (A s : Finset α) :
    Integrable (fun x => appellCoefficient ρ F (s ∩ A) x*appellCoefficient ρ F (s\A) x) ρ ∧
    (∫ x,appellCoefficient ρ F (s ∩ A) x*appellCoefficient ρ F (s\A) x ∂ρ)=
      ∑ p ∈ crossingPartitions A s,∏ b ∈ p.parts,jointCumulant ρ F b := by
  simp_rw [appell_product]
  exact ⟨(integrate_label_series ρ F hf _ s).1,
    (integrate_label_series ρ F hf _ s).2.trans
      (two_slot_expansion A _ (by simp [labelMoment]) s)⟩

end
end SlabHeat3D
