import SlabHeat3D.DriftMatrixBound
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

def gradeGradientCost (ν g : ℝ) (k : ℕ) :=
  (2*((k+1:ℕ):ℝ)^2+2*(k:ℝ))*Real.exp (gradeExponent ν g*(((k+1:ℕ):ℝ)+1)^2)^2

def driftExponent (ν g : ℝ) := 2*gradeExponent ν g+6*driftCost ν g

theorem grade_gradient_cost_nonneg (ν g : ℝ) (k : ℕ) : 0≤gradeGradientCost ν g k := by
  unfold gradeGradientCost; positivity

theorem grade_cost_le_twice (ν g : ℝ) : max 0 (degreeExponent ν g)≤2*gradeExponent ν g := by
  unfold gradeExponent
  linarith [le_max_left (0:ℝ) (degreeExponent ν g)]

include hg
theorem drift_small {b : ℕ} {C : ℝ} (hc : driftExponent ν g≤C)
    (hn : 0≤ε) (small : ε*Real.exp (C*((b:ℝ)+1)^4)≤1/10) :
    ε*Real.exp (2*gradeExponent ν g*((b:ℝ)+1)^4)≤1/10 := by
  have le : 2*gradeExponent ν g≤C := by
    unfold driftExponent at hc
    linarith [drift_cost_one (ν:=ν) hg]
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right le (by positivity))) hn).trans small

/-- Reserve the degree factors and the uniform drift norm inside
the same exponential as the two errors in the first line of (175). -/
theorem drift_budget {b : ℕ} {C : ℝ} (hb : k+1≤b) (hc : driftExponent ν g≤C) :
    F*(((k+1:ℕ):ℝ)*Real.exp (2*gradeExponent ν g*((b:ℝ)+1)^4)+gradeGradientCost ν g k)≤
      Real.exp (C*((b:ℝ)+1)^4) := by
  let j := ((k+1:ℕ):ℝ)
  let q := ((b:ℝ)+1)^4
  let r := Real.exp (2*gradeExponent ν g*q)
  have fp := zero_le_one.trans (drift_cost_one (ν:=ν) hg)
  have gp : 0≤gradeExponent ν g := by unfold gradeExponent; positivity
  have j1 : 1≤j := by simp [j]
  have jk : (k:ℝ)≤j := by simp [j]
  have a : (j+1)^2≤q := by
    calc
      _ ≤ ((b:ℝ)+1)^2 := by unfold j; gcongr
      _ ≤ q := pow_le_pow_right₀ (by simp) (by decide)
  have e : Real.exp (gradeExponent ν g*(j+1)^2)^2≤r := by
    rw [sq,←Real.exp_add,←two_mul,←mul_assoc]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left a (by positivity))
  have p : j+(2*j^2+2*(k:ℝ))≤6*q := by nlinarith
  have t : F*(j+(2*j^2+2*(k:ℝ)))≤Real.exp (6*F*q) := by
    linarith only [mul_le_mul_of_nonneg_left p fp,Real.add_one_le_exp (6*F*q)]
  change F*(j*r+(2*j^2+2*(k:ℝ))*Real.exp (gradeExponent ν g*(j+1)^2)^2)≤Real.exp (C*q)
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left e (by positivity : 0≤2*j^2+2*(k:ℝ)))) fp).trans ?_
  rw [←add_mul,←mul_assoc]
  refine (mul_le_mul_of_nonneg_right t (by unfold r; positivity)).trans ?_
  unfold r
  rw [←Real.exp_add,←add_mul,add_comm (6*F)]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc (by unfold q; positivity))

end
end SlabHeat3D
