import SlabHeat3D.MarkedPartition
import SlabHeat3D.SubsetProduct

namespace SlabHeat3D
open Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {α : Type*} [DecidableEq α] {s : Finset α}
local infixl:70 " ⋆ₛ " => subsetProduct

def reciprocalWeight (k : ℕ) : ℝ := (-1:ℝ)^k*(k.factorial:ℝ)

def reciprocalMoment (M : Finset α → ℝ) (s : Finset α) :=
  ∑ p : Finpartition s,reciprocalWeight p.parts.card*∏ b ∈ p.parts,M b

private theorem removed_term (M : Finset α → ℝ) (p : Finpartition s) (b : Finset α)
    (hb : b ∈ p.parts) :
    M b*(reciprocalWeight (p.parts.erase b).card*(∏ a ∈ p.parts.erase b,M a))=
      cumulantWeight p.parts.card*(∏ a ∈ p.parts,M a) := by
  rw [card_erase_of_mem hb,←prod_erase_mul _ M hb]
  unfold reciprocalWeight cumulantWeight
  ring

theorem marked_moment_sum (M w : Finset α → ℝ) (s : Finset α) :
    (∑ b ∈ s.powerset.erase ∅,w b*M b*reciprocalMoment M (s\b))=
      ∑ p : Finpartition s,(∑ b ∈ p.parts,w b)*
        (cumulantWeight p.parts.card*∏ b ∈ p.parts,M b) := by
  unfold reciprocalMoment
  simp only [Finset.mul_sum,Finset.sum_mul]
  rw [←sum_marked_partition s (fun b q => w b*M b*(reciprocalWeight q.card*∏ a ∈ q,M a))]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro b hb
  rw [mul_assoc,removed_term M p b hb]

private theorem weight_cancel {k : ℕ} (hk : 0<k) :
    (k:ℝ)*cumulantWeight k= -reciprocalWeight k := by
  cases k with
  | zero => omega
  | succ k =>
    simp only [cumulantWeight,reciprocalWeight,Nat.succ_sub_one,Nat.factorial_succ,
      Nat.cast_mul,pow_succ]
    ring

theorem reciprocal_moment_identity (M : Finset α → ℝ) (h : M ∅=1) :
    M ⋆ₛ reciprocalMoment M=emptyCoefficient := by
  funext t
  by_cases ht : t=∅
  · subst t
    have e (p : Finpartition (∅ : Finset α)) : p.parts=∅ :=
      Finpartition.parts_eq_empty_iff.mpr rfl
    simp [subsetProduct,emptyCoefficient,h,reciprocalMoment,e,reciprocalWeight]
    change Fintype.card (Finpartition (⊥ : Finset α))=1
    exact Fintype.card_unique
  rw [subsetProduct,←Finset.sum_erase_add _ _ (show ∅ ∈ t.powerset by simp),h,sdiff_empty,one_mul,
    emptyCoefficient,if_neg ht]
  have u := marked_moment_sum M (fun _ => 1) t
  simp only [one_mul,Finset.sum_const,nsmul_eq_mul,mul_one] at u
  rw [u,reciprocalMoment,←Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro p _
  have hp := Finset.card_pos.mpr (p.parts_nonempty ht)
  rw [←mul_assoc,weight_cancel hp,neg_mul,neg_add_cancel]

def markMoment (i : α) (M : Finset α → ℝ) (b : Finset α) :=
  (if i ∈ b then (1:ℝ) else 0)*M b

/-- A mixed derivative of the formal log is the marked derivative of the
moment series times its reciprocal. This agrees with the partition formula. -/
theorem marked_cumulant (M : Finset α → ℝ) {i : α} (hi : i ∈ s) :
    (markMoment i M ⋆ₛ reciprocalMoment M) s=partitionCumulant M s := by
  rw [subsetProduct,←Finset.sum_erase_add _ _ (show ∅ ∈ s.powerset by simp)]
  simp only [markMoment,notMem_empty,if_false,zero_mul,add_zero]
  rw [marked_moment_sum M (fun b => if i ∈ b then 1 else 0)]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_eq_single (p.part i)]
  · simp [p.mem_part_self.mpr hi]
  · intro b hb hn
    exact if_neg (fun h => hn (p.part_eq_of_mem hb h).symm)
  · exact fun h => (h (p.part_mem.mpr hi)).elim

end
end SlabHeat3D
