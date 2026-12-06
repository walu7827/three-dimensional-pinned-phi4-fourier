import SlabHeat3D.RawGramDerivatives
import SlabHeat3D.VariationOperators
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
variable {α β : Type*} [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β]
local notation "W" => Set.Icc (0:ℝ) 1
local notation "G" => fun (a : α → J) (d : β → J) (t : ℝ) =>
  rawAppellGram (staticLaw ν g ε v t) a d

local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "Δ" => fun (a : α → J) (d : β → J) =>
  rawAppellGram (gibbs n M ν g ε) a d-rawAppellGram (referenceGibbs U) a d
variable {L : ℕ} (ha : Fintype.card α≤L) (hd : Fintype.card β≤L)
local notation "R" => Real.exp (variationExponent ν g*((L:ℝ)+1)^2)
include ha hd

include hh in
/-- Two interpolation variations of every rectangular Gram block
before passing from q,p to energy coordinates. -/
theorem raw_gram_derivative_operators :
    ArrayOperatorBound (fun a d => derivWithin (G a d) W h) (ε*R) ∧
    ArrayOperatorBound (fun a d => iteratedDerivWithin 2 (G a d) W h) (ε^2*R) := by
  obtain ⟨row,col⟩ := raw_gram_variations (α:=α) (β:=β) (n:=n) (M:=M) hν hg he hs
  exact derivative_operators he (variation_cost_nonneg _ _ _)
    (variation_cost_growth ν g (show Fintype.card α+Fintype.card β≤2*L by omega))
    G row col hh

/-- The original Gibbs and Hartree reference laws are the two
endpoints. This form includes zero coupling. -/
theorem raw_gram_taylor :
    ArrayOperatorBound Δ (ε*R) ∧
    ArrayOperatorBound (fun a d => Δ a d-derivWithin (G a d) W 0) (ε^2*R) := by
  obtain ⟨row,col⟩ := raw_gram_variations (α:=α) (β:=β) (n:=n) (M:=M) hν hg he hs
  have e := endpoint_operators he (variation_cost_nonneg _ _ _)
    (variation_cost_growth ν g (show Fintype.card α+Fintype.card β≤2*L by omega))
    G row col
  simpa only [static_law_actual,static_law_harmonic] using e

/-- R21 §2 step 3 in raw coordinates, with the powers of the
coupling divided out only at positive coupling. The derivative
itself is still to be identified at the harmonic endpoint. -/
theorem raw_gram_scaled_taylor (hp : 0<ε) :
    ArrayOperatorBound (fun a d => derivWithin (G a d) W 0/ε) R ∧
    ArrayOperatorBound (fun a d => (Δ a d-derivWithin (G a d) W 0)/ε^2) R := by
  have b := raw_gram_derivative_operators (n:=n) (M:=M) hν hg he hs
    (show (0:ℝ) ∈ W by simp) ha hd
  have e := raw_gram_taylor (n:=n) (M:=M) hν hg he hs ha hd
  exact ⟨array_bound_div hp b.1,array_bound_div (pow_pos hp 2) e.2⟩

end
end SlabHeat3D
