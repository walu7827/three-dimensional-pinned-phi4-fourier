import SlabHeat3D.DegreeGramTaylor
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
local notation "W" => Set.Icc (0:ℝ) 1

theorem chart_block_deriv (B : Matrix I I ℝ)
    (A : (Fin k → J) → (Fin l → J) → ℝ → ℝ) (D : (Fin k → J) → (Fin l → J) → ℝ)
    (hd : ∀ i j,HasDerivWithinAt (A i j) (D i j) W h) (a : Fin k → J) (d : Fin l → J) :
    HasDerivWithinAt (fun t => chartBlock B (fun i j => A i j t) a d)
      (chartBlock B D a d) W h := by
  unfold chartBlock arraySandwich
  apply HasDerivWithinAt.div_const
  apply HasDerivWithinAt.fun_sum
  intro i _
  apply HasDerivWithinAt.fun_sum
  intro j _
  exact (hd i j).const_mul _

local notation "G" => fun (i j : ℕ) (a : Fin i → J) (d : Fin j → J) (t : ℝ) =>
  rawAppellGram (staticLaw ν g ε v t) a d
local notation "F" => fun (a d : T) (t : ℝ) => degreeGram U (staticLaw ν g ε v t) a d

/-- Both actual derivatives on the closed interpolation interval.
The energy root is held fixed along this path. -/
theorem degree_gram_differentiation (a d : T) :
    TwiceAlong (F a d)
      (fun t => chartBlock U (fun i j => derivWithin (G _ _ i j) W t) a.2 d.2)
      (fun t => chartBlock U (fun i j => iteratedDerivWithin 2 (G _ _ i j) W t) a.2 d.2) := by
  have b (i : Fin a.1.val → J) (j : Fin d.1.val → J) :=
    twice_along_canonical (raw_gram_differentiation hν hg he hs i j)
  intro t ht
  have e : Set.EqOn (F a d)
      (fun u => chartBlock U (fun i j => G _ _ i j u) a.2 d.2) W :=
    fun _ hu => normalized_gram_change hν hg he hs hu U a.2 d.2
  exact ⟨(chart_block_deriv U _ _ (fun i j => (b i j t ht).1) a.2 d.2).congr e (e ht),
    chart_block_deriv U _ _ (fun i j => (b i j t ht).2) a.2 d.2⟩

theorem degree_gram_first_at_zero (a d : T) :
    derivWithin (F a d) W 0=ε*degreeFirst U v ρ a d := by
  have e := (twice_along_values (degree_gram_differentiation hν hg he hs a d)).1
    (show (0:ℝ) ∈ W by simp)
  simpa only [raw_first_at_harmonic hν hg he hs,chart_block_scale,degreeFirst] using e

include hh in
theorem degree_gram_derivative_bounds :
    ArrayOperatorBound (fun a d : T => derivWithin (F a d) W h) (ε*R) ∧
    ArrayOperatorBound (fun a d : T => iteratedDerivWithin 2 (F a d) W h) (ε^2*R) := by
  have b (i : ℕ) (hi : i≤L) (j : ℕ) (hj : j≤L) :=
    raw_gram_derivative_operators (n:=n) (M:=M) hν hg he hs hh
      (by simpa using hi : Fintype.card (Fin i)≤L) (by simpa using hj : Fintype.card (Fin j)≤L)
  have e (a d : T) := twice_along_values (degree_gram_differentiation hν hg he hs a d)
  constructor
  · simp_rw [fun a d : T => (e a d).1 hh]
    exact chart_direct_bound hν hg he hs (fun i j a d => derivWithin (G i j a d) W h)
      he (fun i hi j hj => (b i hi j hj).1)
  · simp_rw [fun a d : T => (e a d).2 hh]
    exact chart_direct_bound hν hg he hs (fun i j a d => iteratedDerivWithin 2 (G i j a d) W h)
      (sq_nonneg ε) (fun i hi j hj => (b i hi j hj).2)

end
end SlabHeat3D
