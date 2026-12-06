import SlabHeat3D.LabelPairContraction
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {α : Type*} [DecidableEq α]
local infixl:70 " ⋆ₛ " => subsetProduct

variable [Fintype α] (A : Finset α) (i : α) (hi : i ∈ A)
    (w : α → ℝ) (f : Finset α → ℝ) (pair : markMoment i f=pairContract i w f)
include hi pair

theorem split_pair_mark :
    markMoment i (splitMoments A f)=
      pairContract i (fun j => if j ∈ A then w j else 0) (splitMoments A f) := by
  funext s
  rw [pair_contract_value]
  by_cases h : i ∈ s
  · have e := congrFun pair (s ∩ A)
    rw [markMoment,if_pos (mem_inter.mpr ⟨h,hi⟩),one_mul,pair_contract_value,
      if_pos (mem_inter.mpr ⟨h,hi⟩)] at e
    rw [markMoment,if_pos h,one_mul,if_pos h,splitMoments,e,Finset.sum_mul]
    have sub : (s ∩ A).erase i ⊆ s.erase i := fun j hj =>
      mem_erase.mpr ⟨(mem_erase.mp hj).1,(mem_inter.mp (mem_erase.mp hj).2).1⟩
    rw [←Finset.sum_subset sub (by
      intro j hj hn
      have n : j ∉ A := fun a => hn (mem_erase.mpr ⟨(mem_erase.mp hj).1,
        mem_inter.mpr ⟨(mem_erase.mp hj).2,a⟩⟩)
      simp [n])]
    apply Finset.sum_congr rfl
    intro j hj
    have a := (mem_inter.mp (mem_erase.mp hj).2).2
    have l : (s.erase i).erase j ∩ A=((s ∩ A).erase i).erase j := by
      ext; simp only [mem_inter,mem_erase]; tauto
    have r : (s.erase i).erase j\A=s\A := by
      ext k
      have u : k=i → k ∈ A := fun e => e.symm ▸ hi
      have v : k=j → k ∈ A := fun e => e.symm ▸ a
      simp only [mem_sdiff,mem_erase]; tauto
    rw [if_pos a,splitMoments,l,r,mul_assoc]
  simp [markMoment,h]

/-- R15 §3 at the Gaussian endpoint. Subtracting the pure logarithm
leaves only partners in the opposite slot for the marked label. -/
theorem two_slot_pair_mark (z : f ∅=1) :
    markMoment i (twoSlotSeries A f)=
      pairContract i (fun j => if j ∈ A then 0 else w j) (twoSlotSeries A f) := by
  let g := splitMoments A f
  let q := twoSlotSeries A f
  let u := fun j => if j ∈ A then w j else 0
  have m : q ⋆ₛ g=f := two_slot_factor A f z
  have b : markMoment i g=pairContract i u g := split_pair_mark A i hi w f pair
  have d := congrArg (markMoment i) m
  rw [mark_product,pair,b,subset_product_comm q (pairContract _ _ _),pair_contract_product,
    subset_product_comm g q,m] at d
  have u' : (fun j => if j ∈ A then 0 else w j)=(fun j => w j-u j) := by
    funext j; simp [u]; split <;> simp
  apply subset_cancel _ _ g (by simp [g,splitMoments,z])
  rw [u',pair_contract_product,m,←pair_contract_sub]
  exact eq_sub_of_add_eq d

theorem two_slot_pair_recursion (z : f ∅=1) {s : Finset α} (h : i ∈ s) :
    twoSlotSeries A f s=∑ j ∈ s\A,w j*twoSlotSeries A f ((s.erase i).erase j) := by
  have e := congrFun (two_slot_pair_mark A i hi w f pair z) s
  rw [markMoment,if_pos h,one_mul,pair_contract_value,if_pos h] at e
  have sub : s\A ⊆ s.erase i := fun j hj =>
    mem_erase.mpr ⟨fun t => (mem_sdiff.mp hj).2 (t.symm ▸ hi),(mem_sdiff.mp hj).1⟩
  rw [e,←Finset.sum_subset sub (by
    intro j hj hn
    have a : j ∈ A := by_contra fun n => hn (mem_sdiff.mpr ⟨(mem_erase.mp hj).2,n⟩)
    simp [a])]
  exact Finset.sum_congr rfl (fun j hj => by rw [if_neg (mem_sdiff.mp hj).2])

end
end SlabHeat3D
