import SlabHeat3D.LabelledDensityBounds
namespace SlabHeat3D
open Finset MeasureTheory ProbabilityTheory Filter Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Real Topology NNReal ENNReal InnerProductSpace ProbabilityTheory Matrix

variable {α X Y : Type*} [DecidableEq α] [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (F : α → X → ℝ) (G : α → Y → ℝ)
local infixl:70 " ⋆ₛ " => subsetProduct

def addedLabels (i : α) (z : X × Y) := F i z.1+G i z.2

theorem independent_label_moment
    (hf : ∀ b,Integrable (fun x => labelProduct F x b) μ)
    (hg : ∀ b,Integrable (fun y => labelProduct G y b) ν) :
    labelMoment (μ.prod ν) (addedLabels F G)=labelMoment μ F ⋆ₛ labelMoment ν G := by
  funext s
  have h (b : Finset α) : Integrable (fun z : X × Y =>
      (∏ i ∈ b,F i z.1)*∏ i ∈ s\b,G i z.2) (μ.prod ν) := (hf b).mul_prod (hg _)
  simp only [labelMoment,addedLabels,prod_add,subsetProduct]
  rw [integral_finset_sum _ (fun b _ => h b)]
  exact sum_congr rfl fun b _ => integral_prod_mul (fun x => ∏ i ∈ b,F i x) (fun y => ∏ i ∈ s\b,G i y)

omit [MeasurableSpace X] [IsProbabilityMeasure ν] in
theorem conditional_label_moment (hg : ∀ b,Integrable (fun y => labelProduct G y b) ν)
    (x : X) (s : Finset α) :
    Integrable (fun y => labelProduct (addedLabels F G) (x,y) s) ν ∧
    (∫ y,labelProduct (addedLabels F G) (x,y) s ∂ν)=(labelProduct F x ⋆ₛ labelMoment ν G) s := by
  have i (b : Finset α) : Integrable (fun y => (∏ j ∈ b,F j x)*∏ j ∈ s\b,G j y) ν :=
    (hg _).const_mul _
  simp only [labelProduct,addedLabels,prod_add]
  refine ⟨integrable_finset_sum _ (fun b _ => i b),?_⟩
  rw [integral_finset_sum _ (fun b _ => i b)]
  simp only [subsetProduct,labelProduct,labelMoment,integral_const_mul]

/-- In the normalized Wick generating series the independent noise
moment factor cancels, with every label retained. -/
theorem conditional_label_series
    (hf : ∀ b,Integrable (fun x => labelProduct F x b) μ)
    (hg : ∀ b,Integrable (fun y => labelProduct G y b) ν)
    (x : X) (s : Finset α) :
    Integrable (fun y => appellCoefficient (μ.prod ν) (addedLabels F G) s (x,y)) ν ∧
    (∫ y,appellCoefficient (μ.prod ν) (addedLabels F G) s (x,y) ∂ν)=appellCoefficient μ F s x := by
  let A := addedLabels F G
  let R := reciprocalMoment (labelMoment (μ.prod ν) A)
  have e : (labelProduct F x ⋆ₛ labelMoment ν G) ⋆ₛ R=fun b => appellCoefficient μ F b x := by
    rw [←appell_normalization μ F x,subset_product_assoc _ (labelMoment μ F),
      ←independent_label_moment F G hf hg,subset_product_assoc]
    rw [reciprocal_moment_identity _ (by simp [labelMoment]),subset_product_unit]
  have i (b : Finset α) : Integrable (fun y => labelProduct A (x,y) b*R (s\b)) ν :=
    (conditional_label_moment F G hg x b).1.mul_const _
  change Integrable (fun y => ∑ b ∈ s.powerset,labelProduct A (x,y) b*R (s\b)) ν ∧
    (∫ y,∑ b ∈ s.powerset,labelProduct A (x,y) b*R (s\b) ∂ν)=_
  refine ⟨integrable_finset_sum _ (fun b _ => i b),?_⟩
  rw [integral_finset_sum _ (fun b _ => i b),←congrFun e s]
  exact sum_congr rfl fun b _ => by
    rw [integral_mul_const,(conditional_label_moment F G hg x b).2]

end
end SlabHeat3D
