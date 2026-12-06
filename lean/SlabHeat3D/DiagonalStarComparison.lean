import SlabHeat3D.DiagonalStarBudget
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

/-- The diagonal contribution to R20 (176) in the original Gibbs
star norm. The raising and lowering components are separate. -/
theorem diagonal_star_comparison {b : ℕ} {C : ℝ} (hb : j≤b)
    (hc : diagonalStarExponent ν g≤C) (small : ε*Real.exp (C*((b:ℝ)+1)^4)≤1/10) :
    ∃ (O : S →ₗ[ℂ] (Ph → ℂ)) (E : S ≃ₗ[ℂ] S) (Q : S →ₗ[ℂ] S),
      DiagonalGradeEstimate U ν g ε (Real.exp (diagonalExponent ν g*((b:ℝ)+1)^4)) O E Q ∧
      ∀ K : S,Integrable (fun x => ‖(O (Q K)-O (harmonicTensor U K)) x‖^2) γ ∧
        Real.sqrt (testPower ν g ε (O (Q K)-O (harmonicTensor U K)))≤
          Real.exp (C*((b:ℝ)+1)^4)*
            (ε*pairAtZero U⁻¹ K.val+ε^2*(cLength K.val/Real.sqrt V)) := by
  have sm := diagonal_star_small hc he small
  obtain ⟨O,E,Q,h⟩ := diagonal_drift_second_line (n:=n) (M:=M) hν hg he hs hb le_rfl sm
  refine ⟨O,E,Q,h,fun K => ?_⟩
  rw [←map_sub]
  obtain ⟨hi,p⟩ := grade_star_transfer hν hg he hs h sm (Q K-harmonicTensor U K)
  obtain ⟨a,b'⟩ := diagonal_star_budget hg hb hc
  refine ⟨hi,(p.trans (mul_le_mul_of_nonneg_left
    (diagonal_read_bound hν hg he hs h K) (Real.sqrt_nonneg _))).trans ?_⟩
  rw [mul_add,mul_add (Real.exp _),←mul_assoc,←mul_assoc (Real.sqrt _) (Real.exp _)]
  exact add_le_add (mul_le_mul_of_nonneg_right a
    (mul_nonneg he (pair_at_zero_nonneg _ _))) (mul_le_mul_of_nonneg_right b'
    (mul_nonneg (sq_nonneg _) (div_nonneg (coeff_nonneg _) (Real.sqrt_nonneg _))))

end
end SlabHeat3D
