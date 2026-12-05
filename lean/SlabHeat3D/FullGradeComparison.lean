import SlabHeat3D.ReturnStarComparison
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
variable {b : ℕ}
local notation "q₀" => ((b:ℝ)+1)^4
local notation "r₀" => Real.exp (diagonalExponent ν g*q₀)
local notation "R₀" => Real.exp (componentExponent ν g*q₀)

/-- R20 (176) with the common growing-degree budget of R21 §2.
O, E and Q are the same true Gibbs coordinates, Gram and diagonal
projection as in (173)–(175). The upper observable is fixed by its
leading coefficient and orthogonality, even when the input is at J.
No quantitative Gram estimate at J+2 is assumed. -/
theorem full_grade_comparison (hn : 0<n) {C : ℝ} (hb : k+1≤b)
    (hc : fullGradeExponent ν g≤C) (small : ε*Real.exp (C*q₀)≤1/10) :
    ∃ (O : S₀ →ₗ[ℂ] (Ph → ℂ)) (E : S₀ ≃ₗ[ℂ] S₀) (Q : S₀ →ₗ[ℂ] S₀),
      DiagonalGradeEstimate U ν g ε r₀ O E Q ∧
      ∀ K : S₀, ∃! u : Ph → ℂ,
        IsGibbsGrade U γ (raisedTensor U⁻¹ K).val u ∧
        Integrable (fun x => ‖(L (O K)-O (harmonicTensor U K)-(ε:ℂ) • u) x‖^2) γ ∧
        Real.sqrt (testPower ν g ε (L (O K)-O (harmonicTensor U K)-(ε:ℂ) • u))≤
          Real.exp (C*q₀)*(ε*pairAtZero U⁻¹ K.val+ε^2*(cLength K.val/Real.sqrt V)) := by
  have budget := full_grade_budget (b:=b) hc
  have sm : ε*R₀≤1/10 :=
    (mul_le_mul_of_nonneg_left (le_trans (by linarith only [Real.exp_pos (componentExponent ν g*q₀)] :
      R₀≤2*R₀) budget) he).trans small
  obtain ⟨O,E,Q,h,d⟩ := diagonal_star_comparison (n:=n) (M:=M) hν hg he hs hb
    (component_exponent_le hν g) sm
  refine ⟨O,E,Q,h,?_⟩
  intro K
  obtain ⟨u,hu,_⟩ := parity_grade_exists hν hg he U (raisedTensor U⁻¹ K).val
  refine ⟨u,⟨hu,?_⟩,fun v hv => gibbs_grade_unique hν hg he hv.1 hu⟩
  obtain ⟨t,w⟩ := lower_grade_comparison hν hg he hs hn hb h sm K hu
  have td := (grade_growth (h.grade (Q K))).sub (grade_growth (h.grade (harmonicTensor U K)))
  obtain ⟨i,e⟩ := gibbs_sum_power hν hg he td t (d K).2 w
  have eq : L (O K)-O (harmonicTensor U K)-(ε:ℂ) • u=
      (O (Q K)-O (harmonicTensor U K))+afterDiagonal ν g ε (O K) u (O (Q K)) := by
    unfold afterDiagonal; abel
  rw [eq]
  rw [←mul_assoc] at e
  exact ⟨i,e.trans (mul_le_mul_of_nonneg_right budget (add_nonneg
    (mul_nonneg he (pair_at_zero_nonneg _ _))
    (mul_nonneg (sq_nonneg _) (div_nonneg (coeff_nonneg _) (Real.sqrt_nonneg _)))))⟩

end
end SlabHeat3D
