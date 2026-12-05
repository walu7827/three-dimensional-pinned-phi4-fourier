import SlabHeat3D.SelectedDriftBound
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

def diagonalExponent (ν g : ℝ) :=
  driftExponent ν g+2*(1+driftCost ν g+6*(1+1/ν)^4*driftCost ν g)

include hg
theorem drift_le_diagonal : driftExponent ν g≤diagonalExponent ν g := by
  have fp := zero_le_one.trans (drift_cost_one (ν:=ν) hg)
  exact le_add_of_nonneg_right (by positivity : 0≤2*(1+F+6*P^4*F))

theorem inverse_drift_small {b : ℕ} {C : ℝ} (hc : diagonalExponent ν g≤C)
    (hn : 0≤ε) (small : ε*Real.exp (C*((b:ℝ)+1)^4)≤1/10) :
    ε*Real.exp (driftExponent ν g*((b:ℝ)+1)^4)≤1/10 :=
  (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right ((drift_le_diagonal hg).trans hc) (by positivity))) hn).trans small

/-- The three prices are the first line error, the Gram Taylor
remainder on C_j K and the Gram deviation on the selected legs.
The factor two is the inverse bound. -/
theorem inverse_drift_budget {b : ℕ} {C : ℝ} (hb : j≤b) (hc : diagonalExponent ν g≤C) :
    let q := ((b:ℝ)+1)^4
    let r := Real.exp (2*gradeExponent ν g*q)
    2*(Real.exp (driftExponent ν g*q)+r*((j:ℝ)*F)+3*r*(2*(j:ℝ)^2*P^4*F))≤
      Real.exp (C*q) := by
  intro q r
  let R := Real.exp (driftExponent ν g*q)
  have fp := zero_le_one.trans (drift_cost_one (ν:=ν) hg)
  have qp : 0≤q := by unfold q; positivity
  have atLeast : 1≤q := one_le_pow₀ (by simp)
  have sqle : (j:ℝ)^2≤q := by
    calc
      _ ≤ ((b:ℝ)+1)^2 := by
        apply pow_le_pow_left₀ (Nat.cast_nonneg _) _ 2
        exact (Nat.cast_le.mpr hb).trans (by linarith)
      _ ≤ q := pow_le_pow_right₀ (by simp) (by decide)
  have le : (j:ℝ)≤q := by nlinarith [show 1≤(j:ℝ) by simp]
  have rr : r≤R := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (show 0≤6*F by positivity)) qp)
  have h : 2*(1+(j:ℝ)*F+3*(2*(j:ℝ)^2*P^4*F))≤Real.exp (2*(1+F+6*P^4*F)*q) := by
    linarith only [atLeast,mul_le_mul_of_nonneg_right le fp,
      mul_le_mul_of_nonneg_right sqle (show 0≤P^4*F by positivity),
      Real.add_one_le_exp (2*(1+F+6*P^4*F)*q)]
  calc
    _ ≤ R*(2*(1+(j:ℝ)*F+3*(2*(j:ℝ)^2*P^4*F))) := by
      change 2*(R+_+_)≤_
      linarith only [mul_le_mul_of_nonneg_right rr (show 0≤(j:ℝ)*F by positivity),
        mul_le_mul_of_nonneg_right rr (show 0≤(j:ℝ)^2*P^4*F by positivity)]
    _ ≤ R*Real.exp (2*(1+F+6*P^4*F)*q) := mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ ≤ _ := by
      unfold R
      rw [←Real.exp_add,←add_mul]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc qp)

end
end SlabHeat3D
