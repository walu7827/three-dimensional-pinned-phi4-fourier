import SlabHeat3D.IndependentCumulant
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {α : Type*} [DecidableEq α] {s : Finset α}
local infixl:70 " ⋆ₛ " => subsetProduct

theorem subset_product_empty (f g : Finset α → ℝ) : (f ⋆ₛ g) ∅=f ∅*g ∅ := by
  simp [subsetProduct]

theorem subset_cancel (f g h : Finset α → ℝ) (z : h ∅=1)
    (e : f ⋆ₛ h=g ⋆ₛ h) : f=g := by
  have a := congrArg (fun t => t ⋆ₛ reciprocalMoment h) e
  simpa only [subset_product_assoc,reciprocal_moment_identity h z,subset_product_unit] using a

theorem mark_product (i : α) (f g : Finset α → ℝ) :
    markMoment i (f ⋆ₛ g)=markMoment i f ⋆ₛ g+f ⋆ₛ markMoment i g := by
  funext t
  simp only [Pi.add_apply,markMoment,subsetProduct,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b hb
  by_cases hi : i ∈ b
  · simp [hi,mem_powerset.mp hb hi]
  · simp [hi]

/-- Mark one label in the logarithm. At the empty set the marked
coefficient is zero, independent of the convention for κ(∅). -/
theorem log_mark (i : α) (f : Finset α → ℝ) :
    markMoment i f ⋆ₛ reciprocalMoment f=markMoment i (partitionCumulant f) := by
  funext t
  by_cases hi : i ∈ t
  · rw [marked_cumulant f hi,markMoment,if_pos hi,one_mul]
  rw [markMoment,if_neg hi,zero_mul]
  apply Finset.sum_eq_zero
  intro b hb
  simp [markMoment,show i ∉ b from fun h => hi (mem_powerset.mp hb h)]

theorem recover_mark (i : α) (f : Finset α → ℝ) (hf : f ∅=1) :
    markMoment i (partitionCumulant f) ⋆ₛ f=markMoment i f := by
  rw [←log_mark,subset_product_assoc,subset_product_comm (reciprocalMoment f),
    reciprocal_moment_identity f hf,subset_product_unit]

private theorem add_product (f g h : Finset α → ℝ) :
    (f+g) ⋆ₛ h=f ⋆ₛ h+g ⋆ₛ h := by
  funext t
  simp only [subsetProduct,Pi.add_apply,add_mul,Finset.sum_add_distrib]

/-- Positive labelled coefficients of log(fg) add. -/
theorem labelled_log_product (f g : Finset α → ℝ) (hf : f ∅=1) (hg : g ∅=1)
    (hs : s.Nonempty) :
    partitionCumulant (f ⋆ₛ g) s=partitionCumulant f s+partitionCumulant g s := by
  obtain ⟨i,hi⟩ := hs
  have z : (f ⋆ₛ g) ∅=1 := by rw [subset_product_empty,hf,hg,one_mul]
  have e : markMoment i (partitionCumulant (f ⋆ₛ g))=
      markMoment i (partitionCumulant f)+markMoment i (partitionCumulant g) := by
    apply subset_cancel _ _ _ z
    rw [recover_mark _ _ z,mark_product,add_product,←subset_product_assoc,
      recover_mark _ _ hf,subset_product_comm f (markMoment i g),
      subset_product_comm f g,←subset_product_assoc _ g f,recover_mark _ _ hg]
  simpa only [Pi.add_apply,markMoment,if_pos hi,one_mul] using congrFun e s

end
end SlabHeat3D
