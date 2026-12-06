import SlabHeat3D.RawBlockDerivatives
import SlabHeat3D.OrderedInsertionSums
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Matrix
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
    (hs : 3*ε<ν^4) {h : ℝ} (hh : h ∈ Set.Icc (0:ℝ) 1)
local notation "J" => SlabCoord (Site n M)
local notation "v" => hartreeProfile n M hν hg he hs
local notation "μ" => staticLaw ν g ε v h
local notation "W" => Set.Icc (0:ℝ) 1
variable {α δ : Type*} [DecidableEq α] [Fintype δ]

variable (A s : Finset α) (a : δ → α → SlabCoord (Site n M))
    (fixed : ∀ i ∈ A,∃ x,∀ j,a j i=x)
    (sep : ∀ j k,(∀ i ∈ s,a j i=a k i) → j=k)
local notation "F" => fun j b => rawCumulant ν g ε v b (a j)

include hh fixed sep

/-- Charge precisely one extra label per insertion, even when both
are in the same block. Each product is summed by restricting the
free coordinate assignment to the underlying blocks. -/
theorem varied_partition_bound (p : Finpartition s) (hp : p ∈ crossingPartitions A s)
    (k : Finset α → ℕ) (m : ℕ) (hm : m≤2) (total : (∑ b ∈ p.parts,k b)=m) :
    (∑ j,|variedProduct p.parts (F j) k h|)≤
      ε^m*variationFactor ν g s.card^(s.card+2) := by
  let B := variationFactor ν g s.card
  have hb : 1≤B := variation_factor_one _ _ _
  let C := fun b : Finset α => ε^(k b)*B^(b.card+k b)
  have cap : (∏ b ∈ p.parts,C b)≤ε^m*B^(s.card+2) := by
    unfold C
    rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,Finset.prod_pow_eq_pow_sum,
      Finset.sum_add_distrib,p.sum_card_parts,total]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb (by omega)) (pow_nonneg he _)
  refine le_trans (partition_row_product p a sep
    (fun b j => iteratedDerivWithin (k b) (F j b) W h) C ?_ ?_) cap
  · intro b _ i j eq
    have e : rawCumulant ν g ε v b (a i)=rawCumulant ν g ε v b (a j) := by
      funext t
      exact joint_cumulant_congr _ _ (fun l hl => by rw [eq l hl])
    dsimp only
    rw [e]
  intro b hb' u inj
  have kb : k b≤2 := by
    have r := Finset.single_le_sum (f:=k) (fun _ _ => Nat.zero_le _) hb'
    omega
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := mem_crossing.mp hp b hb'
  obtain ⟨bx,ax⟩ := mem_inter.mp hx
  obtain ⟨by',ay⟩ := mem_sdiff.mp hy
  obtain ⟨q,hq⟩ := fixed x ax
  exact raw_block_order_cost hν hg he (Finset.card_le_card (p.subset hb'))
    (raw_block_sums hν hg he hs hh b bx by' (fun eq => ay (eq ▸ ax))
      (fun z => a (u z)) q (fun z => hq _) inj) kb

theorem partition_derivative_sums (p : Finpartition s) (hp : p ∈ crossingPartitions A s) :
    let C := ((s.card:ℝ)+2)^2*variationFactor ν g s.card^(s.card+2)
    (∑ j,|firstProduct p.parts (F j) h|)≤ε*C ∧
    (∑ j,|secondProduct p.parts (F j) h|)≤ε^2*C := by
  have d : (p.parts.card:ℝ)≤(s.card:ℝ)+2 := by
    exact_mod_cast (p.card_parts_le_card.trans (Nat.le_add_right s.card 2))
  have b := zero_le_one.trans (variation_factor_one ν g s.card)
  exact ordered_insertion_sums p.parts F h d (by have := Nat.cast_nonneg (α:=ℝ) s.card; linarith)
    he (pow_nonneg b _) (varied_partition_bound hν hg he hs hh A s a fixed sep p hp)

end
end SlabHeat3D
