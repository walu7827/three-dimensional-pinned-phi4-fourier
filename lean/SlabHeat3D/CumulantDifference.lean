import SlabHeat3D.MomentPartitions

namespace SlabHeat3D
open Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {α : Type*} [DecidableEq α] {s : Finset α}

private theorem moment_product_difference {ι : Type*} (p : Finset ι)
    (f g w : ι → ℝ) {δ : ℝ}
    (h : ∀ b ∈ p, |f b|≤w b ∧ |g b|≤w b ∧ |f b-g b|≤δ*w b) :
    |(∏ b ∈ p,f b)-(∏ b ∈ p,g b)|≤p.card*δ*(∏ b ∈ p,w b) := by
  classical
  induction p using Finset.induction_on with
  | empty => simp
  | @insert a p ha ih =>
    obtain ⟨u,_,v⟩ := h a (mem_insert_self _ _)
    have t (b) (hb : b ∈ p) := h b (mem_insert_of_mem hb)
    have e : |∏ b ∈ p,g b|≤∏ b ∈ p,w b := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun b hb => (t b hb).2.1)
    rw [prod_insert ha,prod_insert ha,prod_insert ha,card_insert_of_notMem ha,Nat.cast_add,Nat.cast_one]
    rw [show f a*(∏ b ∈ p,f b)-g a*(∏ b ∈ p,g b)=
        f a*((∏ b ∈ p,f b)-(∏ b ∈ p,g b))+(f a-g a)*(∏ b ∈ p,g b) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    exact (add_le_add (mul_le_mul u (ih t) (abs_nonneg _) ((abs_nonneg _).trans u))
      (mul_le_mul v e (abs_nonneg _) ((abs_nonneg _).trans v))).trans_eq (by ring)

/-- R21 §2, step 2. Each moment is charged by its own block size.
Summing those sizes before estimating is essential when the rank grows. -/
theorem partition_cumulant_difference (M N : Finset α → ℝ) {B δ : ℝ}
    (hb : 0≤B) (hd : 0≤δ)
    (h : ∀ b ⊆ s, b.Nonempty →
      |M b|≤B^b.card ∧ |N b|≤B^b.card ∧ |M b-N b|≤δ*B^b.card) :
    |partitionCumulant M s-partitionCumulant N s|≤
      (s.card:ℝ)^s.card*s.card.factorial*(s.card:ℝ)*δ*B^s.card := by
  unfold partitionCumulant
  rw [←Finset.sum_sub_distrib]
  have t (p : Finpartition s) := moment_product_difference p.parts M N (fun b => B^b.card)
    (fun b u => h b (p.subset u) (p.nonempty_of_mem_parts u))
  have e (p : Finpartition s) :
      |cumulantWeight p.parts.card*(∏ b ∈ p.parts,M b)-
        cumulantWeight p.parts.card*(∏ b ∈ p.parts,N b)|≤
        (s.card.factorial:ℝ)*(s.card*δ*B^s.card) := by
    have u := t p
    rw [Finset.prod_pow_eq_pow_sum,p.sum_card_parts] at u
    rw [←mul_sub,abs_mul]
    exact mul_le_mul (cumulant_weight_bound p) (u.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr p.card_parts_le_card) hd) (by positivity))) (abs_nonneg _) (by positivity)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum fun p _ => e p).trans
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hc : (Fintype.card (Finpartition s):ℝ)≤(s.card:ℝ)^s.card := by
    exact_mod_cast labelled_partition_count s
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by ring)

end
end SlabHeat3D
