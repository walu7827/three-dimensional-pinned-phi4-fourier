import SlabHeat3D.Multi194Partition
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Filter
open scoped Matrix Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "v₀" => hartreeProfile n M p zero_le_one a s
variable {α : Type*} [DecidableEq α] {δ : Type*} [Fintype δ]
variable {h R : ℝ}

variable {S : Finset α} (q : Finpartition S)
def tailBudget194 (ν : ℝ) {S : Finset α} (q : Finpartition S) :=
  ((S.card:ℝ)+2)^2*weight194 ν q

include p in
theorem budget_pos194 : 0≤tailBudget194 ν q :=
  mul_nonneg (sq_nonneg _) (weight_pos194 p q)

def rawPart194 (z : α → J) (t : ℝ) :=
  ∏ b ∈ q.parts,rawCumulant ν 1 ε v₀ b z t

/-- First difference for lower degrees, or its remainder after the
harmonic first variation for equal degrees. -/
def residual194 (second : Bool) (f : ℝ → ℝ) :=
  f 1-f 0-(if second then derivWithin f (Set.Icc (0:ℝ) 1) 0 else 0)

def power194 (second : Bool) (ε : ℝ) := if second then ε^2 else ε

include a in
theorem power_pos194 (second : Bool) : 0≤power194 second ε := by
  unfold power194
  split <;> positivity
variable (z : δ → α → SlabCoord (Site n M))
    (anchor : ∀ b ∈ q.parts,∃ x ∈ b,∃ y ∈ b,x≠y ∧ ∃ w,∀ l,z l x=w)
    (sep : ∀ l t,(∀ i ∈ S,z l i=z t i) → l=t)
    {B : Finset α} (hb : B ∈ q.parts) {i j : α} (hi : i ∈ B) (hj : j ∈ B)
    (far : ∀ l,R≤slabDistance (componentSite (z l i)) (componentSite (z l j)))
include anchor sep hb hi hj far

/-- Absolute sums at the actual and harmonic endpoints. Taylor is
applied to the entire family at a common interpolation parameter. -/
theorem row_tail194 (second : Bool) :
    (∑ l,|residual194 second (rawPart194 p a s q (z l))|)≤
      power194 second ε*(Real.exp (-rate194 ν S.card*R)*tailBudget194 ν q) := by
  let f := fun l b => rawCumulant ν 1 ε v₀ b (z l)
  let C := Real.exp (-rate194 ν S.card*R)*tailBudget194 ν q
  have cp : 0≤C := mul_nonneg (Real.exp_pos _).le (budget_pos194 p q)
  have u : RowVariations ε C (fun l => rawPart194 p a s q (z l)) := by
    apply row_variations_of_formula _ (fun l => firstProduct q.parts (f l))
      (fun l => secondProduct q.parts (f l))
    · intro l
      exact twice_along_product q.parts (f l)
        (fun b h => raw_block_derivatives p zero_le_one a s b (q.nonempty_of_mem_parts h) _)
    intro t ht
    have d : (q.parts.card:ℝ)≤(S.card:ℝ)+2 := by
      exact_mod_cast q.card_parts_le_card.trans (Nat.le_add_right S.card 2)
    unfold C tailBudget194
    rw [mul_left_comm (Real.exp _)]
    exact ordered_insertion_sums q.parts f t d (by have := Nat.cast_nonneg (α:=ℝ) S.card; linarith)
      a (mul_nonneg (Real.exp_pos _).le (weight_pos194 p q))
      (partition_tail194 p a s q z anchor sep hb hi hj far ht)
  have t := row_variation_endpoints cp u
  cases second
  · simpa only [residual194,power194,Bool.false_eq_true,if_false,sub_zero] using t.1
  exact t.2

end
end SlabHeat3D.EulerSum
