import SlabHeat3D.DiagonalReading
import SlabHeat3D.GradeStarTransfer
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
local notation "TG" => Function.HasTemperateGrowth
local notation "B" => energyDriftMatrix U
local notation "V" => slabVolume n M
local notation "X" => Fin (k+1) → J
local notation "F" => driftCost ν g
local notation "S" => symmetricTensors J (k+1)
local notation "j" => (k+1:ℕ)
local notation "P" => (1+1/ν)

def diagonalStarExponent (ν g : ℝ) := diagonalExponent ν g+2+6*(1+1/ν)^2

theorem diagonal_star_small {b : ℕ} {C : ℝ} (hc : diagonalStarExponent ν g≤C)
    (hn : 0≤ε) (small : ε*Real.exp (C*((b:ℝ)+1)^4)≤1/10) :
    ε*Real.exp (diagonalExponent ν g*((b:ℝ)+1)^4)≤1/10 := by
  have e : diagonalExponent ν g≤C := by
    unfold diagonalStarExponent at hc
    linarith [sq_nonneg P]
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right e (by positivity))) hn).trans small

include hg in
theorem diagonal_star_budget {b : ℕ} {C : ℝ} (hb : j≤b) (hc : diagonalStarExponent ν g≤C) :
    let q := ((b:ℝ)+1)^4
    let t := Real.sqrt (2*(Nat.factorial j:ℝ))
    t*(6*(j:ℝ)^2*P^2)≤Real.exp (C*q) ∧
    t*Real.exp (diagonalExponent ν g*q)≤Real.exp (C*q) := by
  intro q t
  have qp : 1≤q := one_le_pow₀ (by simp)
  have qn := zero_le_one.trans qp
  have le : ((j:ℝ)+1)^2≤q := by
    calc
      _ ≤ ((b:ℝ)+1)^2 := by gcongr
      _ ≤ q := pow_le_pow_right₀ (by simp) (by decide)
  have d0 : 0≤diagonalExponent ν g := by
    apply le_trans _ (drift_le_diagonal hg)
    have f := zero_le_one.trans (drift_cost_one (ν:=ν) hg)
    unfold driftExponent gradeExponent
    positivity
  have fac : t≤Real.exp (2*q) := by
    have a := (factorial_exp_square j).trans (Real.exp_le_exp.mpr le)
    have b' : (2:ℝ)≤Real.exp q := by linarith [Real.add_one_le_exp q]
    have e := mul_le_mul b' a (Nat.cast_nonneg _) (Real.exp_pos _).le
    rw [←Real.exp_add,←two_mul] at e
    have h : (1:ℝ)≤Nat.factorial j := by exact_mod_cast Nat.factorial_pos j
    refine le_trans (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩) e
    nlinarith
  have p : 6*(j:ℝ)^2*P^2≤Real.exp (6*P^2*q) := by
    have h := mul_le_mul_of_nonneg_right
      (show (j:ℝ)^2≤q by nlinarith [Nat.cast_nonneg (α:=ℝ) j]) (sq_nonneg P)
    linarith only [h,Real.add_one_le_exp (6*P^2*q)]
  unfold diagonalStarExponent at hc
  constructor
  · refine (mul_le_mul fac p (by positivity) (Real.exp_pos _).le).trans ?_
    rw [←Real.exp_add,←add_mul]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [hc,d0]) qn)
  · refine (mul_le_mul_of_nonneg_right fac (Real.exp_pos _).le).trans ?_
    rw [←Real.exp_add,←add_mul]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith [sq_nonneg P]) qn)

end
end SlabHeat3D
