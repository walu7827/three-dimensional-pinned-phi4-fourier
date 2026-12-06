import SlabHeat3D.ChartGrowth
import SlabHeat3D.HarmonicInsertion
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
local notation "I" => Site n M
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "H" => physicalHartree n M hν hg he hs
variable {k l L : ℕ}
local notation "ρ" => referenceGibbs U
local notation "γ" => gibbs n M ν g ε
local notation "T" => DegreeIndex J L
local notation "R" => Real.exp (chartExponent ν g (variationExponent ν g)*((L:ℝ)+1)^2)

/-- The actual Appell Gram in energy coordinates, on all degrees
through L with a square root factorial on each side. -/
def degreeGram (B : Matrix I I ℝ) (m : Measure (Phase n M)) (a d : T) :=
  normalizedGram B m a.2 d.2

def degreeFirst (B : Matrix I I ℝ) (c : Field n M) (m : Measure (Phase n M)) (a d : T) :=
  chartBlock B (harmonicFirstEntry c m) a.2 d.2

def rawGramFamily (m : Measure (Phase n M)) (k l : ℕ) :=
  fun (a : Fin k → J) (d : Fin l → J) => rawAppellGram m a d

include hh in
theorem degree_gram_change :
    degreeGram (L:=L) U μ=chartDirect U (rawGramFamily μ) := by
  funext a d
  exact normalized_gram_change hν hg he hs hh U a.2 d.2

theorem degree_gram_actual :
    degreeGram (L:=L) U γ=chartDirect U (rawGramFamily γ) := by
  simpa only [static_law_actual] using degree_gram_change (L:=L) (n:=n) (M:=M)
    hν hg he hs (show (1:ℝ) ∈ Set.Icc (0:ℝ) 1 by simp)

theorem degree_gram_harmonic :
    degreeGram (L:=L) U ρ=chartDirect U (rawGramFamily ρ) := by
  simpa only [static_law_harmonic] using degree_gram_change (L:=L) (n:=n) (M:=M)
    hν hg he hs (show (0:ℝ) ∈ Set.Icc (0:ℝ) 1 by simp)

include hh in
theorem degree_gram_bound :
    ArrayOperatorBound (degreeGram (L:=L) U μ)
      (Real.exp (chartExponent ν g (rawGramExponent ν g)*((L:ℝ)+1)^2)) := by
  rw [degree_gram_change hν hg he hs hh,←one_mul (Real.exp _)]
  apply chart_direct_bound hν hg he hs _ zero_le_one
  intro i hi j hj
  rw [one_mul]
  exact raw_gram_operator hν hg he hs hh (by simpa using hi : Fintype.card (Fin i)≤L)
    (by simpa using hj : Fintype.card (Fin j)≤L)

theorem degree_first_bound (hp : 0<ε) :
    ArrayOperatorBound (degreeFirst (L:=L) U v ρ) R := by
  rw [←one_mul (Real.exp _)]
  apply chart_direct_bound hν hg he hs
    (fun i j (a : Fin i → J) (d : Fin j → J) => harmonicFirstEntry v ρ a d) zero_le_one
  intro i hi j hj
  rw [one_mul]
  exact raw_harmonic_first_bound hν hg he hs hp (by simpa using hi : Fintype.card (Fin i)≤L)
    (by simpa using hj : Fintype.card (Fin j)≤L)

end
end SlabHeat3D
