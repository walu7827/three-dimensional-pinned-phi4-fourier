import SlabHeat3D.BlockProductDerivatives
import SlabHeat3D.VariationCost
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false


variable {ι δ : Type*} [Fintype δ]

theorem sum_abs_family (s : Finset ι) (f : ι → δ → ℝ) {C N : ℝ}
    (hc : 0≤C) (hn : (s.card:ℝ)≤N) (hf : ∀ i ∈ s,(∑ j,|f i j|)≤C) :
    (∑ j,|∑ i ∈ s,f i j|)≤N*C := by
  refine (Finset.sum_le_sum (fun j _ => Finset.abs_sum_le_sum_abs (fun i => f i j) s)).trans ?_
  rw [Finset.sum_comm]
  exact (Finset.sum_le_sum (fun i hi => hf i hi)).trans
    (by rw [Finset.sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hn hc)

variable [DecidableEq ι] (s : Finset ι) (f : δ → ι → ℝ → ℝ) (t : ℝ)
    {N ε C : ℝ} (hn : (s.card:ℝ)≤N) (h1 : 1≤N) (he : 0≤ε) (hc : 0≤C)
    (bound : ∀ k : ι → ℕ,∀ m : ℕ,m≤2 → (∑ i ∈ s,k i)=m →
      (∑ j,|variedProduct s (f j) k t|)≤ε^m*C)

include hn h1 he hc bound

/-- The two marks range independently over the blocks, so the
diagonal and both orders of distinct insertions are included. -/
theorem ordered_insertion_sums :
    (∑ j,|firstProduct s (f j) t|)≤ε*(N^2*C) ∧
    (∑ j,|secondProduct s (f j) t|)≤ε^2*(N^2*C) := by
  have h0 : 0≤N := zero_le_one.trans h1
  constructor
  · have lim : N*(ε^1*C)≤ε*(N^2*C) := by
      rw [pow_one,mul_left_comm]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by nlinarith : N≤N^2) hc) he
    refine le_trans (sum_abs_family s (fun i j => variedProduct s (f j) (addInsertion 0 i) t)
      (by positivity) hn ?_) lim
    intro i hi
    exact bound _ 1 (by decide) (by rw [insertion_sum s _ hi]; simp)
  · have lim : N*(N*(ε^2*C))=ε^2*(N^2*C) := by ring
    rw [←lim]
    refine sum_abs_family s (fun i j => ∑ l ∈ s,
      variedProduct s (f j) (addInsertion (addInsertion 0 i) l) t) (by positivity) hn ?_
    intro i hi
    refine sum_abs_family s (fun l j =>
      variedProduct s (f j) (addInsertion (addInsertion 0 i) l) t) (by positivity) hn ?_
    intro l hl
    exact bound _ 2 le_rfl (by rw [insertion_sum s _ hl,insertion_sum s _ hi]; simp)

end
end SlabHeat3D
