import SlabHeat3D.StripOrthogonalGrade
import SlabHeat3D.ReversedGenerator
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

/-- Subtract the true rise and the actual diagonal output in (175). -/
def afterDiagonal (ν g ε : ℝ) (f u q : Ph → ℂ) :=
  equilibriumAction ν g ε f-(ε:ℂ) • u-q

include hν hg he

theorem after_diagonal_test {f u q p : Ph → ℂ} (hf : TG f) (hu : TG u) (hq : TG q) (hp : TG p)
    (z : (∫ x,conj (p x)*u x ∂γ)=0) :
    (∫ x,conj (p x)*afterDiagonal ν g ε f u q x ∂γ)=
      (∫ x,conj (p x)*L f x ∂γ)-(∫ x,conj (p x)*q x ∂γ) := by
  have a := tempered_pair_integrable hν hg he hp (action_growth hf ν g ε)
  have b := (tempered_pair_integrable hν hg he hp hu).const_mul (ε:ℂ)
  have c := tempered_pair_integrable hν hg he hp hq
  simp only [afterDiagonal,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sub,
    mul_left_comm _ (ε:ℂ)]
  refine (integral_sub (a.sub b) c).trans ?_
  simp only [Pi.sub_apply]
  rw [integral_sub a b,integral_const_mul,z,mul_zero,sub_zero]

theorem after_diagonal_low (A : Matrix I I ℝ) (inv : A*B=1)
    {O : S →ₗ[ℂ] (Ph → ℂ)} (ho : ∀ H,IsGibbsGrade B γ H.val (O H))
    {K Q : S} (proj : IsDiagonalOutput ν g ε O K Q) {u : Ph → ℂ}
    (hu : IsGibbsGrade B γ (raisedTensor A K).val u) :
    GradeParts (k+1) (afterDiagonal ν g ε (O K) u (O Q)) ∧
    afterDiagonal ν g ε (O K) u (O Q) ∈ phasePolys n M k := by
  have d := parts_sub (grade_rise_remainder hν hg he A inv (ho K) hu)
    (grade_parts hν hg he (ho Q))
  refine ⟨d,strip_orthogonal_grade hν hg he A inv (parts_phase d) ?_⟩
  intro H a ha
  rw [gibbs_grade_unique hν hg he ha (ho H)]
  have z := (hu.2 (phase_polys_mono (Nat.le_succ _) (parts_phase (grade_parts hν hg he (ho H))))).2
  exact (after_diagonal_test hν hg he (grade_growth (ho K)) (grade_growth hu)
    (grade_growth (ho Q)) (grade_growth (ho H)) z).trans (sub_eq_zero.mpr (proj H).2.2)

theorem after_diagonal_two_lower (A : Matrix I I ℝ) (inv : A*B=1)
    {O : symmetricTensors J (k+2) →ₗ[ℂ] (Ph → ℂ)}
    (ho : ∀ H,IsGibbsGrade B γ H.val (O H)) {K Q : symmetricTensors J (k+2)}
    (proj : IsDiagonalOutput ν g ε O K Q) {u : Ph → ℂ}
    (hu : IsGibbsGrade B γ (raisedTensor A K).val u) :
    afterDiagonal ν g ε (O K) u (O Q) ∈ phasePolys n M k := by
  obtain ⟨d,p⟩ := after_diagonal_low hν hg he A inv ho proj hu
  exact strip_orthogonal_grade hν hg he A inv p (fun _ _ ha =>
    opposite_parts_pair hν hg he d (grade_parts hν hg he ha))

end
end SlabHeat3D
