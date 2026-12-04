import SlabHeat3D.ComplexAppellPair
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

local notation "E" => Real.exp (chartExponent ν g (variationExponent ν g)*(((L+1:ℕ):ℝ)+1)^2)
local notation "V" => slabVolume n M

theorem factorial_input_power {X : Type*} [Fintype X] (K : (Fin k → X) → ℂ) :
    (∑ a,‖factorialInput K a‖^2)=(k.factorial:ℝ)*∑ a,‖K a‖^2 := by
  simp only [factorialInput,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,
    Real.sq_sqrt (Nat.cast_nonneg _),mul_sum]

/-- The first inequality of R20 (173), squared. The factorial converts
from normalized coordinates to the original tensor and V is the actual
slab volume in the paper's star norm. -/
theorem gibbs_grade_power {b : ℕ} {C : ℝ} (hb : L+1≤b)
    (hc : max 0 (degreeExponent ν g)≤C) (small : ε*Real.exp (C*((b:ℝ)+1)^4)≤1/10)
    (K : (Fin (L+1) → J) → ℂ) (hk : ∀ p t,K (slotPerm p t)=K t)
    {f : Ph → ℂ} (hf : IsGibbsGrade U γ K f) :
    Integrable (fun x => ‖(energyAppellTensor U γ K-f) x‖^2) γ ∧
    testPower ν g ε (energyAppellTensor U γ K-f)≤
      8*((L+1).factorial:ℝ)*(ε*E)^2*((∑ a,‖K a‖^2)/V) := by
  obtain ⟨z,hz,_,bound⟩ := low_appell_projection hν hg he hs (Nat.lt_succ_self L) hb hc small
    (factorialInput K) (by intro p t; simp only [factorialInput,hk])
  rw [factorial_input_power] at bound
  have e := gibbs_grade_unique hν hg he hf (appell_residual_grade hν hg he hs K z hz)
  rw [e,sub_sub_cancel]
  obtain ⟨hi,le⟩ := lower_evaluation_square hν hg he hs
    (principal_gram_small ((Nat.le_succ L).trans hb) hc small he) z
  refine ⟨hi,?_⟩
  rw [testPower,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ slab_volume_pos.le
  exact (le.trans (mul_le_mul_of_nonneg_left bound (by norm_num : (0:ℝ)≤2))).trans_eq (by ring)

/-- Degree cost of undoing the square root factorial normalization. -/
theorem factorial_exp_square (j : ℕ) :
    (j.factorial:ℝ)≤Real.exp (((j:ℝ)+1)^2) := by
  have a : (j.factorial:ℝ)≤(j:ℝ)^j := by exact_mod_cast Nat.factorial_le_pow j
  have b : (j:ℝ)≤Real.exp j := by linarith [Real.add_one_le_exp (j:ℝ)]
  refine (a.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) b j)).trans ?_
  rw [←Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α:=ℝ) j])

def gradeExponent (ν g : ℝ) := max 0 (degreeExponent ν g)+4

theorem grade_factorial_budget (ν g : ℝ) (j : ℕ) :
    8*(j.factorial:ℝ)*Real.exp (chartExponent ν g (variationExponent ν g)*((j:ℝ)+1)^2)^2≤
      Real.exp (gradeExponent ν g*((j:ℝ)+1)^2)^2 := by
  have a : (2:ℝ)≤Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have b : (8:ℝ)≤Real.exp 3 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) a 3
    rw [←Real.exp_nat_mul] at h
    norm_num at h
    exact h
  have c : chartExponent ν g (variationExponent ν g)≤max 0 (degreeExponent ν g) :=
    (le_max_right _ _).trans (le_max_right _ _)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul b (factorial_exp_square j)
    (Nat.cast_nonneg _) (Real.exp_pos _).le) (sq_nonneg _)).trans ?_
  rw [←Real.exp_add,←Real.exp_nat_mul,←Real.exp_nat_mul,←Real.exp_add]
  apply Real.exp_le_exp.mpr
  unfold gradeExponent
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right c (sq_nonneg ((j:ℝ)+1)),Nat.cast_nonneg (α:=ℝ) j]

theorem gibbs_grade_star_bound {b : ℕ} {C : ℝ} (hb : L+1≤b)
    (hc : max 0 (degreeExponent ν g)≤C) (small : ε*Real.exp (C*((b:ℝ)+1)^4)≤1/10)
    (K : (Fin (L+1) → J) → ℂ) (hk : ∀ p t,K (slotPerm p t)=K t)
    {f : Ph → ℂ} (hf : IsGibbsGrade U γ K f) :
    Real.sqrt (testPower ν g ε (energyAppellTensor U γ K-f))≤
      ε*Real.exp (gradeExponent ν g*(((L+1:ℕ):ℝ)+1)^2)*Real.sqrt ((∑ a,‖K a‖^2)/V) := by
  have p := (gibbs_grade_power hν hg he hs hb hc small K hk hf).2
  have vpos : 0<V := slab_volume_pos
  have nn : 0≤(∑ a,‖K a‖^2)/V := by positivity
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,p.trans ?_⟩
  rw [mul_pow,mul_pow,Real.sq_sqrt nn,mul_pow]
  apply mul_le_mul_of_nonneg_right _ nn
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (grade_factorial_budget ν g (L+1)) (sq_nonneg _)

end
end SlabHeat3D
