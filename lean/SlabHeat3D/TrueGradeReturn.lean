import SlabHeat3D.ThreeGibbsGrades
import SlabHeat3D.FactorialReturn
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

/-- Exact lower coefficient. E and F are the lower and upper
Gibbs Gram operators. The factorial ratio is inside weightedReturn. -/
def trueReturn (A : Matrix I I ℝ) (ε : ℝ) (E : S ≃ₗ[ℂ] S) (F : T ≃ₗ[ℂ] T) (K : T) : S :=
  E.symm ((ε:ℂ) • reverseTensor (weightedReturn A (F (reverseTensor K))))

private theorem tensor_test_separates (X Y : S)
    (h : ∀ H : S,(∑ t,conj (H.val t)*X.val t)=∑ t,conj (H.val t)*Y.val t) : X=Y := by
  have z : (∑ t,conj ((X-Y).val t)*(X-Y).val t)=0 := by
    change (∑ t,conj ((X-Y).val t)*(X.val t-Y.val t))=0
    simp only [mul_sub,sum_sub_distrib,sub_eq_zero]
    exact h _
  rw [tensor_self_pair,Complex.ofReal_eq_zero] at z
  exact sub_eq_zero.mp (Subtype.ext (coeff_zero (x:=(X-Y).val) (by rw [cLength,z,Real.sqrt_zero])))

include hν hg he

/-- Both reversals and both Gram factors are retained. This equality
precedes the order ε² truncation between (175) and (176). -/
theorem true_grade_return (hn : 0<n) (A : Matrix I I ℝ) (inv : A*B=1)
    (lo : DiagonalGradeEstimate B ν g ε r O E Q)
    (hi : DiagonalGradeEstimate B ν g ε r P F W)
    (K : T) {u : Ph → ℂ} (hu : IsGibbsGrade B γ (raisedTensor A K).val u) :
    afterDiagonal ν g ε (P K) u (P (W K))=O (trueReturn A ε E F K) := by
  obtain ⟨D,hd⟩ := three_gibbs_grades hν hg he hn A inv hi.grade
    ((hi.projection K _).mpr rfl) hu
  have e := gibbs_grade_unique hν hg he hd (lo.grade D)
  rw [e]
  apply congrArg O
  apply E.injective
  rw [trueReturn,LinearEquiv.apply_symm_apply]
  apply tensor_test_separates
  intro H
  have hp := parts_phase (grade_parts hν hg he (lo.grade H))
  have z := remaining_pair hν hg he (Q:=W K) hi.grade hu
    (phase_polys_mono (Nat.le_succ _) hp)
  rw [e,(lo.gram H D).2,descent_reversed_pair hν hg he hn A inv (lo.grade H) (hi.grade K)
    (hi.grade (raisedTensor A (reverseTensor H)))] at z
  have rev := (hi.gram (raisedTensor A (reverseTensor H)) (reverseTensor K)).2
  rw [reverse_grade_map hν hg he P hi.grade K] at rev
  simp only [Function.comp_apply] at rev
  rw [rev,factorial_return_pair,reverse_test_pair] at z
  apply mul_left_cancel₀ (show ((k+1).factorial:ℂ)≠0 by exact_mod_cast (Nat.factorial_ne_zero (k+1)))
  rw [z]
  simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,
    mul_left_comm _ (ε:ℂ),←mul_sum]

end
end SlabHeat3D
