import SlabHeat3D.LabelledLog
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {α : Type*} [DecidableEq α] {s : Finset α}
local infixl:70 " ⋆ₛ " => subsetProduct

theorem split_empty_coefficient (A : Finset α) :
    splitMoments A emptyCoefficient=emptyCoefficient := by
  funext t
  have e : t=∅ ↔ t ∩ A=∅ ∧ t\A=∅ := by
    constructor
    · rintro rfl; simp
    · intro h
      ext i
      have b := congrArg (fun s => i ∈ s) h.1
      have c := congrArg (fun s => i ∈ s) h.2
      simp only [mem_inter,mem_sdiff,notMem_empty,eq_iff_iff] at b c ⊢
      tauto
  unfold splitMoments emptyCoefficient
  rw [if_congr e rfl rfl]
  split_ifs <;> simp_all

/-- Multiplication of labelled series commutes with separating the
two sets of labels. Each chosen subset splits uniquely into two. -/
theorem split_product (A : Finset α) (f g : Finset α → ℝ) :
    splitMoments A f ⋆ₛ splitMoments A g=splitMoments A (f ⋆ₛ g) := by
  funext t
  simp only [splitMoments,subsetProduct]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [←Finset.sum_product']
  apply Finset.sum_bij' (fun b _ => (b ∩ A,b\A)) (fun p _ => p.1 ∪ p.2)
  · intro b hb
    have h := mem_powerset.mp hb
    exact mem_product.mpr ⟨mem_powerset.mpr (inter_subset_inter h (Finset.Subset.refl A)),
      mem_powerset.mpr (sdiff_subset_sdiff h (Finset.Subset.refl A))⟩
  · intro p hp
    obtain ⟨a,b⟩ := mem_product.mp hp
    exact mem_powerset.mpr (union_subset ((mem_powerset.mp a).trans inter_subset_left)
      ((mem_powerset.mp b).trans sdiff_subset))
  · intro b _
    ext i
    simp only [mem_union,mem_inter,mem_sdiff]
    tauto
  · rintro ⟨b,d⟩ hp
    obtain ⟨a,c⟩ := mem_product.mp hp
    apply Prod.ext <;> ext i <;>
      have u : i ∈ b → i ∈ A := fun h => (mem_inter.mp (mem_powerset.mp a h)).2 <;>
      have w : i ∈ d → i ∉ A := fun h => (mem_sdiff.mp (mem_powerset.mp c h)).2 <;>
      simp only [mem_union,mem_inter,mem_sdiff] <;> tauto
  · intro b _
    have a : (t\b) ∩ A=(t ∩ A)\(b ∩ A) := by
      ext; simp only [mem_sdiff,mem_inter]; tauto
    have d : (t\b)\A=(t\A)\(b\A) := by
      ext; simp only [mem_sdiff]; tauto
    dsimp only
    rw [a,d]
    ring

theorem split_reciprocal (A : Finset α) (f : Finset α → ℝ) (hf : f ∅=1) :
    splitMoments A (reciprocalMoment f)=reciprocalMoment (splitMoments A f) := by
  have z : splitMoments A f ∅=1 := by simp [splitMoments,hf]
  apply subset_cancel _ _ _ z
  rw [subset_product_comm _ (splitMoments A f),split_product,reciprocal_moment_identity f hf,
    split_empty_coefficient,subset_product_comm,reciprocal_moment_identity _ z]

end
end SlabHeat3D
