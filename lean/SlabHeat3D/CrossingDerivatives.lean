import SlabHeat3D.VariedPartition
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

/-- Exact derivatives of the whole crossing sum. Both sums retain
their marks, including both orders of a pair of distinct blocks. -/
theorem crossing_derivatives (z : α → J) :
    let f := fun b => rawCumulant ν g ε v b z
    TwiceAlong (fun t => ∑ p ∈ crossingPartitions A s,∏ b ∈ p.parts,f b t)
      (fun t => ∑ p ∈ crossingPartitions A s,firstProduct p.parts f t)
      (fun t => ∑ p ∈ crossingPartitions A s,secondProduct p.parts f t) := by
  intro f
  apply twice_along_sum (crossingPartitions A s)
    (fun p t => ∏ b ∈ p.parts,f b t) (fun p => firstProduct p.parts f)
    (fun p => secondProduct p.parts f)
  intro p _
  exact twice_along_product p.parts f
    (fun b hb => raw_block_derivatives hν hg he hs b (p.nonempty_of_mem_parts hb) z)

include fixed sep hh in
theorem crossing_derivative_sums :
    (∑ j,|∑ p ∈ crossingPartitions A s,firstProduct p.parts (F j) h|)≤
      ε*variationCost ν g s.card ∧
    (∑ j,|∑ p ∈ crossingPartitions A s,secondProduct p.parts (F j) h|)≤
      ε^2*variationCost ν g s.card := by
  have hc : ((crossingPartitions A s).card:ℝ)≤((s.card:ℝ)+2)^s.card := by
    have u : ((crossingPartitions A s).card:ℝ)≤(s.card:ℝ)^s.card := by
      exact_mod_cast (Finset.card_le_univ (crossingPartitions A s)).trans (labelled_partition_count s)
    exact u.trans (pow_le_pow_left₀ (by positivity) (by linarith) _)
  have b := zero_le_one.trans (variation_factor_one ν g s.card)
  have k := partition_derivative_sums hν hg he hs hh A s a fixed sep
  unfold variationCost
  constructor
  · have d := sum_abs_family (crossingPartitions A s) (fun p (j : δ) => firstProduct p.parts (F j) h)
      (C:=ε*(((s.card:ℝ)+2)^2*variationFactor ν g s.card^(s.card+2)))
      (by positivity) hc (fun p hp => (k p hp).1)
    exact d.trans_eq (mul_left_comm _ _ _)
  · have d := sum_abs_family (crossingPartitions A s) (fun p (j : δ) => secondProduct p.parts (F j) h)
      (C:=ε^2*(((s.card:ℝ)+2)^2*variationFactor ν g s.card^(s.card+2)))
      (by positivity) hc (fun p hp => (k p hp).2)
    exact d.trans_eq (mul_left_comm _ _ _)

end
end SlabHeat3D
