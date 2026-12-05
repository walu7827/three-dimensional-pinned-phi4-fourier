import SlabHeat3D.FullGradeBudget
import SlabHeat3D.GibbsSumPower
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
local notation "S" => symmetricTensors J (k+1)
local notation "T" => symmetricTensors J (k+3)
variable {O : symmetricTensors (SlabCoord (Site n M)) (k+1) →ₗ[ℂ] (Phase n M → ℂ)}
    {E : symmetricTensors (SlabCoord (Site n M)) (k+1) ≃ₗ[ℂ]
      symmetricTensors (SlabCoord (Site n M)) (k+1)}
    {Q : symmetricTensors (SlabCoord (Site n M)) (k+1) →ₗ[ℂ]
      symmetricTensors (SlabCoord (Site n M)) (k+1)}
    {P : symmetricTensors (SlabCoord (Site n M)) (k+3) →ₗ[ℂ] (Phase n M → ℂ)}
    {F : symmetricTensors (SlabCoord (Site n M)) (k+3) ≃ₗ[ℂ]
      symmetricTensors (SlabCoord (Site n M)) (k+3)}
    {W : symmetricTensors (SlabCoord (Site n M)) (k+3) →ₗ[ℂ]
      symmetricTensors (SlabCoord (Site n M)) (k+3)} {r : ℝ}
variable {b : ℕ}
local notation "q₀" => ((b:ℝ)+1)^4
local notation "r₀" => Real.exp (diagonalExponent ν g*q₀)
local notation "R₀" => Real.exp (componentExponent ν g*q₀)

theorem return_star_comparison (hb : k+3≤b)
    (lo : DiagonalGradeEstimate U ν g ε r₀ O E Q)
    (hi : DiagonalGradeEstimate U ν g ε r₀ P F W) (small : ε*r₀≤1/10) (K : T) :
    cLength ((trueReturn U⁻¹ ε E F K).val-(ε:ℂ) • (leadingReturn U⁻¹ K).val)≤
      R₀*ε^2*cLength K.val ∧
    Real.sqrt (testPower ν g ε (O (trueReturn U⁻¹ ε E F K)))≤
      R₀*(ε*pairAtZero U⁻¹ K.val+ε^2*(cLength K.val/Real.sqrt V)) := by
  obtain ⟨a,d,c⟩ := descent_budget hν hg hb
  constructor
  · exact (return_expansion hν hg he hs lo hi (Real.exp_pos _).le K).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right c (sq_nonneg _)) (coeff_nonneg _))
  · refine (grade_star_transfer hν hg he hs lo small _).2.trans
      ((mul_le_mul_of_nonneg_left (return_normalized hν hg he hs lo hi (Real.exp_pos _).le K)
        (Real.sqrt_nonneg _)).trans ?_)
    rw [mul_add,mul_add (Real.exp _),←mul_assoc,←mul_assoc (Real.sqrt _) (4*returnCost ν k*P₀^2*r₀)]
    exact add_le_add (mul_le_mul_of_nonneg_right a
      (mul_nonneg he (pair_at_zero_nonneg _ _))) (mul_le_mul_of_nonneg_right d
      (mul_nonneg (sq_nonneg _) (div_nonneg (coeff_nonneg _) (Real.sqrt_nonneg _))))

/-- The exact observable remaining after the upper and diagonal grades
have been subtracted. Includes j=1,2 where this observable vanishes. -/
theorem lower_grade_comparison (hn : 0<n) (hb : k+1≤b)
    (hi : DiagonalGradeEstimate U ν g ε r₀ O E Q) (small : ε*R₀≤1/10)
    (K : S) {u : Ph → ℂ} (hu : IsGibbsGrade U γ (raisedTensor U⁻¹ K).val u) :
    TG (afterDiagonal ν g ε (O K) u (O (Q K))) ∧
    Real.sqrt (testPower ν g ε (afterDiagonal ν g ε (O K) u (O (Q K))))≤
      R₀*(ε*pairAtZero U⁻¹ K.val+ε^2*(cLength K.val/Real.sqrt V)) := by
  have inv := (physical_energy_root_inverse (n:=n) (M:=M) hν hg he hs).1
  have t := (after_diagonal_low hν hg he U⁻¹ inv hi.grade
    ((hi.projection K _).mpr rfl) hu).2
  refine ⟨phase_polys_growth t,?_⟩
  by_cases h : k+1≤2
  · rw [bottom_grades hν hg he hn U⁻¹ inv hi.grade ((hi.projection K _).mpr rfl) hu h]
    simp only [testPower,Pi.zero_apply,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,integral_zero,zero_div,Real.sqrt_zero]
    exact mul_nonneg (Real.exp_pos _).le (add_nonneg
      (mul_nonneg he (pair_at_zero_nonneg _ _))
      (mul_nonneg (sq_nonneg _) (div_nonneg (coeff_nonneg _) (Real.sqrt_nonneg _))))
  obtain ⟨l,e⟩ : ∃ l,k=l+2 := ⟨k-2,by omega⟩
  subst k
  have hc := component_exponent_le hν g
  obtain ⟨O',E',Q',lo,_⟩ := diagonal_star_comparison (n:=n) (M:=M) hν hg he hs
    (show l+1≤b by omega) hc small
  rw [true_grade_return hν hg he hn U⁻¹ inv lo hi K hu]
  exact (return_star_comparison hν hg he hs hb lo hi (diagonal_star_small hc he small) K).2

end
end SlabHeat3D
