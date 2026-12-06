import SlabHeat3D.IndependentCumulant
import SlabHeat3D.CumulantDifference
import SlabHeat3D.DiameterSplit

namespace SlabHeat3D
open Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {α : Type*} [DecidableEq α] {s : Finset α}

/-- The two groups use the original lower moments. Their product satisfies
the same size bound because the label counts add. -/
theorem split_moment_bound (M : Finset α → ℝ) (A : Finset α) {B : ℝ} (hB : 0≤B)
    (h : ∀ t ⊆ s,|M t|≤B^t.card) (t : Finset α) (ht : t ⊆ s) :
    |splitMoments A M t|≤B^t.card := by
  rw [splitMoments,abs_mul]
  apply (mul_le_mul (h _ (inter_subset_left.trans ht)) (h _ (sdiff_subset.trans ht))
    (abs_nonneg _) (by positivity : 0≤B^(t ∩ A).card)).trans
  rw [←pow_add,Finset.card_inter_add_card_sdiff]

/-- R21 §2.2. The only decay input is a two-group covariance estimate
for subset products. No cumulant estimate is assumed. -/
theorem cumulant_two_group_bound (M : Finset α → ℝ) (h0 : M ∅=1)
    (d : α → α → ℝ) (zero : ∀ i,d i i=0) (tri : ∀ i j k,d i k≤d i j+d j k)
    {x y : α} (hx : x ∈ s) (hy : y ∈ s) (hne : x≠y) (hd : 0≤d x y)
    {B D c : ℝ} (hB : 0≤B) (hD : 0≤D)
    (hm : ∀ t ⊆ s,|M t|≤B^t.card)
    (cov : ∀ a ⊆ s,∀ b ⊆ s,Disjoint a b → a.Nonempty → b.Nonempty →
      ∀ L : ℝ,(∀ i ∈ a,∀ j ∈ b,L≤d i j) →
      |M (a ∪ b)-M a*M b|≤D*Real.exp (-c*L)*B^(a.card+b.card)) :
    |partitionCumulant M s|≤(s.card:ℝ)^s.card*s.card.factorial*(s.card:ℝ)*
      (D*Real.exp (-c*(d x y/s.card)))*B^s.card := by
  obtain ⟨A,ha,hb,hsep⟩ := diameter_group_split d zero tri hx hy hne hd
  have e := split_cumulant_zero A M h0 ha hb
  rw [←sub_zero (partitionCumulant M s),←e]
  apply partition_cumulant_difference M _ hB (by positivity)
  intro t ht _
  refine ⟨hm _ ht,split_moment_bound M A hB hm t ht,?_⟩
  have u : (t ∩ A) ∪ (t\A)=t := by ext; simp; tauto
  unfold splitMoments
  by_cases h : (t ∩ A).Nonempty
  · by_cases k : (t\A).Nonempty
    · have w := cov (t ∩ A) (inter_subset_left.trans ht) (t\A) (sdiff_subset.trans ht)
        (Finset.disjoint_left.mpr fun _ p q => (mem_sdiff.mp q).2 (mem_inter.mp p).2)
        h k (d x y/s.card) (fun i hi j hj =>
          hsep i (mem_inter.mpr ⟨ht (mem_inter.mp hi).1,(mem_inter.mp hi).2⟩)
            j (mem_sdiff.mpr ⟨ht (mem_sdiff.mp hj).1,(mem_sdiff.mp hj).2⟩))
      rwa [u,card_inter_add_card_sdiff] at w
    · have v := Finset.not_nonempty_iff_eq_empty.mp k
      rw [v,union_empty] at u
      rw [v,u,h0,mul_one,sub_self,abs_zero]
      positivity
  · have v := Finset.not_nonempty_iff_eq_empty.mp h
    rw [v,empty_union] at u
    rw [v,u,h0,one_mul,sub_self,abs_zero]
    positivity

end
end SlabHeat3D
