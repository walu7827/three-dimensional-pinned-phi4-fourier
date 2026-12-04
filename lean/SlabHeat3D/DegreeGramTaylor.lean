import SlabHeat3D.DegreeGram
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

/-- R20 (173), comparison before the single projection onto lower
orders. The bound includes every off-diagonal degree block. -/
theorem degree_gram_difference :
    ArrayOperatorBound (fun a d : T => degreeGram U γ a d-degreeGram U ρ a d) (ε*R) := by
  let A := fun i j (a : Fin i → J) (d : Fin j → J) => rawAppellGram γ a d-rawAppellGram ρ a d
  have e : (fun a d : T => degreeGram U γ a d-degreeGram U ρ a d)=chartDirect U A := by
    rw [degree_gram_actual,degree_gram_harmonic]
    funext a d
    exact (chart_block_sub U (rawAppellGram γ) (rawAppellGram ρ) a.2 d.2).symm
  rw [e]
  apply chart_direct_bound hν hg he hs A he
  intro i hi j hj
  exact (raw_gram_taylor hν hg he hs (by simpa using hi : Fintype.card (Fin i)≤L)
    (by simpa using hj : Fintype.card (Fin j)≤L)).1

/-- R21 §2 step 3 on the factorial-normalized direct sum. The
first term is still the full harmonic insertion, before pairings
and the lower-degree projection in R20 (174). -/
theorem degree_gram_taylor :
    ArrayOperatorBound (fun a d : T =>
      degreeGram U γ a d-degreeGram U ρ a d-ε*degreeFirst U v ρ a d) (ε^2*R) := by
  let A := fun i j (a : Fin i → J) (d : Fin j → J) =>
    rawAppellGram γ a d-rawAppellGram ρ a d-ε*harmonicFirstEntry v ρ a d
  have e : (fun a d : T =>
      degreeGram U γ a d-degreeGram U ρ a d-ε*degreeFirst U v ρ a d)=chartDirect U A := by
    rw [degree_gram_actual,degree_gram_harmonic]
    funext a d
    simp only [chartDirect,A,degreeFirst,chart_block_sub,chart_block_scale]
    rfl
  rw [e]
  apply chart_direct_bound hν hg he hs A (sq_nonneg ε)
  intro i hi j hj
  exact raw_harmonic_expansion hν hg he hs (by simpa using hi : Fintype.card (Fin i)≤L)
    (by simpa using hj : Fintype.card (Fin j)≤L)

theorem degree_gram_scaled_remainder (hp : 0<ε) :
    ArrayOperatorBound (fun a d : T =>
      (degreeGram U γ a d-degreeGram U ρ a d-ε*degreeFirst U v ρ a d)/ε^2) R :=
  array_bound_div (pow_pos hp 2) (degree_gram_taylor hν hg he hs)

end
end SlabHeat3D
