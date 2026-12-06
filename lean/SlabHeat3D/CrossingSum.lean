import SlabHeat3D.PartitionRows
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {α : Type*} [DecidableEq α] {s : Finset α}
local infixl:70 " ⋆ₛ " => subsetProduct

variable {δ : Type*} [Fintype δ]

theorem partition_cost (p : Finpartition s) (K : ℕ → ℝ)
    (hn : ∀ i,0≤K i) (hm : Monotone K) :
    (∏ b ∈ p.parts,K b.card^b.card)≤K s.card^s.card := by
  calc
    _≤∏ b ∈ p.parts,K s.card^b.card :=
      Finset.prod_le_prod (fun _ _ => pow_nonneg (hn _) _)
        (fun _ hb => pow_le_pow_left₀ (hn _) (hm (card_le_card (p.subset hb))) _)
    _=_ := by rw [Finset.prod_pow_eq_pow_sum,p.sum_card_parts]

/-- R21 §2 step 3. Charge the sum of block sizes once, then the
number of labelled partitions. Both costs are independent of volume. -/
theorem crossing_sum_bound (A s : Finset α) (f : Finset α → δ → ℝ)
    (K : ℕ → ℝ) (hn : ∀ i,0≤K i) (hm : Monotone K)
    (hb : ∀ p ∈ crossingPartitions A s,
      (∑ j,|∏ b ∈ p.parts,f b j|)≤∏ b ∈ p.parts,K b.card^b.card) :
    (∑ j,|∑ p ∈ crossingPartitions A s,∏ b ∈ p.parts,f b j|)≤
      (s.card:ℝ)^s.card*K s.card^s.card := by
  have hc : ((crossingPartitions A s).card:ℝ)≤(s.card:ℝ)^s.card := by
    exact_mod_cast (Finset.card_le_univ (crossingPartitions A s)).trans (labelled_partition_count s)
  refine (Finset.sum_le_sum (fun j _ => Finset.abs_sum_le_sum_abs
    (fun p => ∏ b ∈ p.parts,f b j) (crossingPartitions A s))).trans ?_
  rw [Finset.sum_comm]
  have d := Finset.sum_le_card_nsmul (crossingPartitions A s)
    (fun p => ∑ j,|∏ b ∈ p.parts,f b j|) (K s.card^s.card)
    (fun p hp => (hb p hp).trans (partition_cost p K hn hm))
  rw [nsmul_eq_mul] at d
  exact d.trans (mul_le_mul_of_nonneg_right hc (pow_nonneg (hn _) _))

end
end SlabHeat3D
