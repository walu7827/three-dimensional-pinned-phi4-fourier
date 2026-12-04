import SlabHeat3D.CrossingSum
import SlabHeat3D.AppellLabels
import SlabHeat3D.RawCumulantBlock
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

variable {α δ : Type*} [DecidableEq α] [Fintype δ]

def rawGramCost (ν g : ℝ) (r : ℕ) := (r:ℝ)^r*componentRankCost ν g 4 r

include hh

/-- Each block contains a fixed and a free label. The value attached
to a fixed label is common to the whole row. -/
theorem raw_partition_sum (A s : Finset α) (a : δ → α → J)
    (fixed : ∀ i ∈ A,∃ x,∀ j,a j i=x)
    (sep : ∀ j k,(∀ i ∈ s,a j i=a k i) → j=k)
    (p : Finpartition s) (hp : p ∈ crossingPartitions A s) :
    (∑ j,|∏ b ∈ p.parts,rawCumulant ν g ε v b (a j) h|)≤
      ∏ b ∈ p.parts,componentRankCost ν g 4 b.card := by
  apply partition_row_product p a sep (fun b j => rawCumulant ν g ε v b (a j) h)
    (fun b => componentRankCost ν g 4 b.card)
  · intro b _ j k eq
    exact joint_cumulant_congr _ _ (fun i hi => by rw [eq i hi])
  intro b hb u inj
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := mem_crossing.mp hp b hb
  obtain ⟨bx,ax⟩ := mem_inter.mp hx
  obtain ⟨by',ay⟩ := mem_sdiff.mp hy
  obtain ⟨q,hq⟩ := fixed x ax
  exact (raw_block_sums hν hg he hs hh b bx by' (fun eq => ay (eq ▸ ax))
    (fun z => a (u z)) q (fun z => hq _) inj).1

theorem raw_crossing_sum (A s : Finset α) (a : δ → α → J)
    (fixed : ∀ i ∈ A,∃ x,∀ j,a j i=x)
    (sep : ∀ j k,(∀ i ∈ s,a j i=a k i) → j=k) :
    (∑ j,|∑ p ∈ crossingPartitions A s,∏ b ∈ p.parts,rawCumulant ν g ε v b (a j) h|)≤
      rawGramCost ν g s.card := by
  have hn := summed_rank_base_nonneg hν hg (by norm_num : (0:ℝ)≤4)
  apply crossing_sum_bound A s (fun b j => rawCumulant ν g ε v b (a j) h)
    (fun r => 2*summedRankBase ν g 4*(r:ℝ)^13)
  · intro i; positivity
  · intro i j le
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast le) _) (by positivity)
  exact raw_partition_sum hν hg he hs hh A s a fixed sep

end
end SlabHeat3D
