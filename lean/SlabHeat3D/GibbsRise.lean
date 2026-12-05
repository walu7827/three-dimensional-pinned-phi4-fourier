import SlabHeat3D.AllParityGrades
import SlabHeat3D.ExactGradeRise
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


include hν hg he

theorem any_grade_exists (B : Matrix I I ℝ) (K : ComplexSlots J (k+1)) :
    ∃ f,IsGibbsGrade B γ K f := by
  cases k with
  | zero => exact ⟨_,linear_top_grade hν hg he B K⟩
  | succ k =>
    obtain ⟨f,p,_⟩ := parity_grade_exists hν hg he B K
    exact ⟨f,p⟩

/-- Removing the prescribed highest homogeneous term leaves at most
the input degree, including the bottom odd grade. -/
theorem action_above_input (A : Matrix I I ℝ) (inv : A*B=1)
    {K : symmetricTensors J (k+1)} {f : Ph → ℂ} (hf : IsGibbsGrade B γ K.val f) :
    GradeParts (k+1) (L f-(ε:ℂ) • energyTop B (raisedTensor A K).val) := by
  have t := harmonic_top_parts B K.val ν g
  have e := action_top B A inv K ν g ε
  cases k with
  | zero =>
    rw [gibbs_grade_unique hν hg he hf (linear_top_grade hν hg he B K.val),e,
      add_sub_cancel_right]
    exact t
  | succ k =>
    have b := parts_action (grade_lower_parts hν hg he hf) ν g ε
    rw [action_diff (grade_growth hf) (phase_polys_growth (parts_phase (top_degree_parts B K.val)))
      ν g ε,e] at b
    have c := parts_add b t
    rw [sub_add_eq_sub_sub,sub_right_comm,sub_add_cancel] at c
    exact c

/-- R20 §2, exact rise ε R_j in the true orthogonal coordinates. -/
theorem grade_rise_remainder (A : Matrix I I ℝ) (inv : A*B=1)
    {K : symmetricTensors J (k+1)} {f u : Ph → ℂ}
    (hf : IsGibbsGrade B γ K.val f)
    (hu : IsGibbsGrade B γ (raisedTensor A K).val u) :
    GradeParts (k+1) (L f-(ε:ℂ) • u) := by
  have t := parts_sub (action_above_input hν hg he A inv hf)
    (parts_real_scale (grade_lower_parts hν hg he hu) ε)
  rwa [smul_sub,sub_sub_sub_cancel_right] at t

end
end SlabHeat3D
