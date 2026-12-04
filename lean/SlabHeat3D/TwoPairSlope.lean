import SlabHeat3D.TwoPairSelection
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Matrix ComplexConjugate
variable {n M : ℕ} [NeZero M] {k l L : ℕ}
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "T" => DegreeIndex J L
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
    (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "γ" => gibbs n M ν g ε
local notation "D" => Real.exp (chartExponent ν g (variationExponent ν g)*((L:ℝ)+1)^2)
local notation "ρ" => referenceGibbs U
local notation "v" => hartreeProfile n M hν hg he hs
local notation "TG" => Function.HasTemperateGrowth
variable {α : Type*} [DecidableEq α] {s : Finset α}

local notation "W" => Set.Icc (0:ℝ) 1
local notation "μ" => staticLaw ν g ε v
local notation "Y" => fun (a : J) (x : Ph) => energyChart U x a

local notation "A" => leftLabels (Fin k) (Fin k)
local notation "Q" => topColumns J k
local notation "Pairs" => Finset.powersetCard 2 (univ : Finset (Fin k))

theorem diagonal_gram_scale (k : ℕ) : gramScale k k=(k.factorial:ℝ) := by
  rw [gramScale,←sq,Real.sq_sqrt (Nat.cast_nonneg _)]

/-- Match the exact energy-coordinate derivative to the first term
already estimated in the full Gram. Keep the factor ε at ε=0. -/
theorem two_pair_slope (a d : Fin k → J) :
    ε*degreeFirst U v ρ (Q a) (Q d)=
      ε*((∑ s ∈ Pairs,∑ t ∈ Pairs,twoPairEntry hν hg he hs a d s t)/(k.factorial:ℝ)) := by
  have h := energy_gram_slope hν hg he hs a d
  dsimp only at h
  rw [two_pair_selection hν hg he hs a d] at h
  have e := (h.div_const (gramScale k k)).derivWithin
    (uniqueDiffOn_Icc (show (0:ℝ)<1 by norm_num) 0 (by simp))
  rw [←degree_gram_first_at_zero]
  exact e.trans (by rw [diagonal_gram_scale,mul_div_assoc])

end
end SlabHeat3D
