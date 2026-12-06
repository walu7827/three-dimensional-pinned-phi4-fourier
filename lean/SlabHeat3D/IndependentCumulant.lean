import SlabHeat3D.MomentReciprocal

namespace SlabHeat3D
open Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {α : Type*} [DecidableEq α] {s : Finset α}
local infixl:70 " ⋆ₛ " => subsetProduct

/-- Subset moments obtained by making the groups independent while keeping
all the moments within either group. -/
def splitMoments (A : Finset α) (M : Finset α → ℝ) (t : Finset α) :=
  M (t ∩ A)*M (t\A)

private def leftMoment (A : Finset α) (M : Finset α → ℝ) (t : Finset α) :=
  if t ⊆ A then M t else 0

private def rightMoment (A : Finset α) (M : Finset α → ℝ) (t : Finset α) :=
  if Disjoint t A then M t else 0

private theorem separate_product (A : Finset α) (L R : Finset α → ℝ) :
    leftMoment A L ⋆ₛ rightMoment A R=fun t => L (t ∩ A)*R (t\A) := by
  funext t
  rw [subsetProduct,Finset.sum_eq_single (t ∩ A)]
  · have e : t\(t ∩ A)=t\A := by ext; simp
    have d : Disjoint (t\A) A := Finset.disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2
    rw [e,leftMoment,if_pos inter_subset_right,rightMoment,if_pos d]
  · intro b hb hn
    unfold leftMoment rightMoment
    split
    next h =>
      split
      next d =>
        exfalso
        apply hn
        apply Finset.Subset.antisymm (subset_inter (mem_powerset.mp hb) h)
        intro i hi
        by_contra hn
        exact Finset.disjoint_left.mp d (mem_sdiff.mpr ⟨(mem_inter.mp hi).1,hn⟩) (mem_inter.mp hi).2
      next => exact mul_zero _
    next => exact zero_mul _
  · exact fun h => (h (mem_powerset.mpr inter_subset_left)).elim

private theorem mark_left_product (A : Finset α) {i : α} (hi : i ∈ A)
    (M : Finset α → ℝ) :
    markMoment i (splitMoments A M)=markMoment i (leftMoment A M) ⋆ₛ rightMoment A M := by
  have e : markMoment i (leftMoment A M)=leftMoment A (markMoment i M) := by
    funext b
    by_cases h : b ⊆ A <;> simp [leftMoment,markMoment,h]
  rw [e,separate_product]
  funext b
  simp [markMoment,splitMoments,hi]

/-- The exact independent replacement in R7 (58) has zero mixed cumulant
in every rank. No independence is assumed for the original Gibbs law. -/
theorem split_cumulant_zero (A : Finset α) (M : Finset α → ℝ) (h : M ∅=1)
    (ha : (s ∩ A).Nonempty) (hb : (s\A).Nonempty) :
    partitionCumulant (splitMoments A M) s=0 := by
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  let L := leftMoment A M
  let R := rightMoment A M
  let N := splitMoments A M
  have hl : L ∅=1 := by simp [L,leftMoment,h]
  have hn : N ∅=1 := by simp [N,splitMoments,h]
  have e : L ⋆ₛ R=N := separate_product A M M
  have r : R ⋆ₛ reciprocalMoment N=reciprocalMoment L := by
    calc
      _=emptyCoefficient ⋆ₛ (R ⋆ₛ reciprocalMoment N) := by
        rw [subset_product_comm emptyCoefficient,subset_product_unit]
      _=(reciprocalMoment L ⋆ₛ L) ⋆ₛ (R ⋆ₛ reciprocalMoment N) := by
        rw [subset_product_comm (reciprocalMoment L),reciprocal_moment_identity L hl]
      _=_ := by
        rw [subset_product_assoc,←subset_product_assoc L,e,reciprocal_moment_identity N hn,subset_product_unit]
  rw [←marked_cumulant _ (mem_inter.mp hi).1,mark_left_product A (mem_inter.mp hi).2,
    subset_product_assoc,r,marked_cumulant _ (mem_inter.mp hi).1]
  apply Finset.sum_eq_zero
  intro p _
  obtain ⟨b,hp,hj'⟩ := p.exists_mem (mem_sdiff.mp hj).1
  have t : L b=0 := if_neg (fun h => (mem_sdiff.mp hj).2 (h hj'))
  rw [Finset.prod_eq_zero hp t,mul_zero]

end
end SlabHeat3D
