import SlabHeat3D.ReturnLeading
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped ComplexConjugate
variable {n M k l : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "Pol" => ParityPolynomial (Phase n M)
local notation "TG" => Function.HasTemperateGrowth
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "γ" => gibbs n M ν g ε
local notation "Θ" => momentumReverse (n:=n) (M:=M)
local notation "L" => equilibriumAction ν g ε
variable {B : Matrix (Site n M) (Site n M) ℝ}

variable (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs
local notation "V" => slabVolume n M
local notation "P₀" => (1+1/ν)
local notation "S₀" => symmetricTensors J (k+1)
local notation "T₀" => symmetricTensors J (k+3)

def componentExponent (ν g : ℝ) := diagonalStarExponent ν g+4*(1+1/ν)^3

def fullGradeExponent (ν g : ℝ) := componentExponent ν g+1

theorem component_exponent_le (hν : 0<ν) (g : ℝ) :
    diagonalStarExponent ν g≤componentExponent ν g :=
  le_add_of_nonneg_right (by positivity)

theorem full_grade_budget {b : ℕ} {C : ℝ} (hc : fullGradeExponent ν g≤C) :
    2*Real.exp (componentExponent ν g*((b:ℝ)+1)^4)≤Real.exp (C*((b:ℝ)+1)^4) := by
  let q := ((b:ℝ)+1)^4
  have h : 1≤q := one_le_pow₀ (by simp)
  have a : (2:ℝ)≤Real.exp q := by linarith only [h,Real.add_one_le_exp q]
  refine (mul_le_mul_of_nonneg_right a (Real.exp_pos _).le).trans ?_
  rw [←Real.exp_add,add_comm]
  apply Real.exp_le_exp.mpr
  simpa only [fullGradeExponent,add_mul,one_mul,q] using
    mul_le_mul_of_nonneg_right hc (zero_le_one.trans h)

include hν hg in
theorem descent_budget {b : ℕ} (hb : k+3≤b) :
    let q := ((b:ℝ)+1)^4
    let t := Real.sqrt (2*((k+1).factorial:ℝ))
    let r := Real.exp (diagonalExponent ν g*q)
    let R := Real.exp (componentExponent ν g*q)
    t*returnCost ν k≤R ∧ t*(4*returnCost ν k*P₀^2*r)≤R ∧ 4*returnCost ν k*P₀^2*r≤R := by
  intro q t r R
  have jp : (k:ℝ)+3≤b := by exact_mod_cast hb
  have pp : 1≤P₀ := le_add_of_nonneg_right (by positivity)
  have cp := return_cost_nonneg k hν
  have m : ((k:ℝ)+1)*(k+2:ℝ)*(k+3:ℝ)≤q := by
    calc
      _ ≤ ((b:ℝ)+1)*((b:ℝ)+1)*((b:ℝ)+1) := by gcongr ?_ * ?_ * ?_ <;> linarith
      _ ≤ q := by
        rw [show ((b:ℝ)+1)*((b:ℝ)+1)*((b:ℝ)+1)=((b:ℝ)+1)^3 by ring]
        exact pow_le_pow_right₀ (by simp) (by decide)
  have c : returnCost ν k≤q*P₀ := by
    unfold returnCost
    rw [div_eq_mul_one_div]
    exact mul_le_mul m (by linarith : 1/ν≤P₀) (by positivity) (by unfold q; positivity)
  have d : 4*returnCost ν k*P₀^2≤Real.exp (4*P₀^3*q) := by
    linarith only [mul_le_mul_of_nonneg_right c (sq_nonneg P₀),Real.add_one_le_exp (4*P₀^3*q)]
  have e0 : 0≤diagonalExponent ν g := by
    apply le_trans _ (drift_le_diagonal hg)
    have a := zero_le_one.trans (drift_cost_one (ν:=ν) hg)
    unfold driftExponent gradeExponent
    positivity
  have r1 : 1≤r := Real.one_le_exp (by unfold q; positivity)
  have t1 : 1≤t := by
    have a : (1:ℝ)≤(k+1).factorial := by exact_mod_cast Nat.factorial_pos _
    exact Real.one_le_sqrt.mpr (by linarith)
  have h : t*(4*returnCost ν k*P₀^2*r)≤R := by
    have a := (diagonal_star_budget (ν:=ν) hg (show k+1≤b by omega) le_rfl).2
    refine le_trans (le_of_eq (show t*(4*returnCost ν k*P₀^2*r)=
      t*r*(4*returnCost ν k*P₀^2) by ring)) ?_
    refine (mul_le_mul a d (by positivity) (Real.exp_pos _).le).trans_eq ?_
    rw [←Real.exp_add,←add_mul]; rfl
  have p : returnCost ν k≤4*returnCost ν k*P₀^2*r := by
    have b' := one_le_pow₀ (n:=2) pp
    calc
      _ ≤ 4*returnCost ν k := by linarith
      _ ≤ _ := le_trans (le_mul_of_one_le_right (by positivity) b')
        (le_mul_of_one_le_right (by positivity) r1)
  exact ⟨(mul_le_mul_of_nonneg_left p (zero_le_one.trans t1)).trans h,h,
    (le_mul_of_one_le_left (by positivity) t1).trans h⟩

end
end SlabHeat3D
