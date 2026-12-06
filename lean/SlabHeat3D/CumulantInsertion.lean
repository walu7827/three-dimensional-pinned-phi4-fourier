import SlabHeat3D.MomentReciprocal

namespace SlabHeat3D
open Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {α : Type*} [DecidableEq α] {s : Finset α}
local infixl:70 " ⋆ₛ " => subsetProduct

theorem inserted_label_cumulant (M : Finset α → ℝ) {i : α} (hi : i ∉ s) :
    partitionCumulant M (insert i s)=
      ((fun b => M (insert i b)) ⋆ₛ reciprocalMoment M) s := by
  rw [←marked_cumulant M (mem_insert_self i s),subsetProduct,Finset.sum_powerset_insert hi]
  have e : (∑ t ∈ s.powerset,markMoment i M t*reciprocalMoment M (insert i s\t))=0 := by
    apply Finset.sum_eq_zero
    intro t ht
    simp [markMoment,show i ∉ t from fun h => hi (mem_powerset.mp ht h)]
  rw [e,zero_add,subsetProduct]
  apply Finset.sum_congr rfl
  intro t _
  rw [insert_sdiff_insert,Finset.sdiff_insert,erase_eq_of_notMem
    (show i ∉ s\t from fun h => hi (mem_sdiff.mp h).1)]
  simp [markMoment]

theorem centered_insertion (M : Finset α → ℝ) (h0 : M ∅=1)
    (hs : s.Nonempty) {i : α} (hi : i ∉ s) :
    ((fun b => M (insert i b)-M {i}*M b) ⋆ₛ reciprocalMoment M) s=
      partitionCumulant M (insert i s) := by
  rw [inserted_label_cumulant M hi,subsetProduct,subsetProduct]
  simp only [sub_mul,mul_assoc,Finset.sum_sub_distrib,←Finset.mul_sum]
  have e := congrFun (reciprocal_moment_identity M h0) s
  rw [subsetProduct,emptyCoefficient,if_neg hs.ne_empty] at e
  rw [e,mul_zero,sub_zero]

theorem partition_first_variation (M V : Finset α → ℝ) (hv : V ∅=0) (s : Finset α) :
    (∑ p : Finpartition s,cumulantWeight p.parts.card*
      ∑ b ∈ p.parts,V b*∏ a ∈ p.parts.erase b,M a)=
    (V ⋆ₛ reciprocalMoment M) s := by
  rw [subsetProduct,←Finset.sum_erase_add _ _ (show ∅ ∈ s.powerset by simp),hv,zero_mul,add_zero]
  unfold reciprocalMoment
  simp only [Finset.mul_sum]
  rw [←sum_marked_partition s (fun b q => V b*(reciprocalWeight q.card*∏ a ∈ q,M a))]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro b hb
  rw [card_erase_of_mem hb]
  unfold reciprocalWeight cumulantWeight
  ring

end
end SlabHeat3D
