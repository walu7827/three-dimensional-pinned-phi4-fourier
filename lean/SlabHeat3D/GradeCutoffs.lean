import SlabHeat3D.GradeVectors
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
open Function
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ}
local notation "G" => gibbs n M ν g ε
local notation "R" => Lp ℝ 2 G
variable (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "P" => gibbsPolynomialSpace (n:=n) (M:=M) hν hg he
local notation "Q" => gibbsNextGrade (n:=n) (M:=M) hν hg he
local notation "π₁" => gibbsGradeProjection (n:=n) (M:=M) hν hg he
local notation "C" => gibbsPolynomialCutoff (n:=n) (M:=M) hν hg he
local notation "v" => realTrial hν hg he
variable (hn : 0<n)

theorem cutoff_pair {d : ℕ} {y : R} (hy : y ∈ P d) (x : R) :
    ⟪y,C d x⟫_ℝ=⟪y,x⟫_ℝ := by
  have e := Submodule.inner_right_of_mem_orthogonal hy
    (Submodule.sub_starProjection_mem_orthogonal (K:=P d) x)
  rw [inner_sub_right] at e
  exact (sub_eq_zero.mp e).symm

theorem grade_difference (d : ℕ) (x : R) :
    π₁ d x=C (d+2) x-C d x := by
  have a : C d x ∈ P d := Submodule.starProjection_apply_mem _ _
  have b : C (d+2) x ∈ P (d+2) := Submodule.starProjection_apply_mem _ _
  have i := gibbs_polynomial_space_nested (n:=n) (M:=M) hν hg he d
  have m : C (d+2) x-C d x ∈ Q d := by
    refine ⟨(P (d+2)).sub_mem b (i a),(Submodule.mem_orthogonal _ _).mpr ?_⟩
    intro y hy
    rw [inner_sub_right,cutoff_pair hν hg he (i hy),cutoff_pair hν hg he hy,sub_self]
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero m
  intro y hy
  rw [real_inner_comm,inner_sub_right,inner_sub_right,cutoff_pair hν hg he hy.1,
    Submodule.inner_left_of_mem_orthogonal a hy.2]
  ring

theorem three_grade_split {d : ℕ} {x : R} (a : x ∈ P (d+6)) (b : x ∈ (P d)ᗮ) :
    x=π₁ d x+π₁ (d+2) x+π₁ (d+4) x := by
  have l : C d x=0 := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero ((P d).zero_mem)
    intro y hy
    simpa using Submodule.inner_left_of_mem_orthogonal hy b
  have u : C (d+6) x=x := Submodule.starProjection_eq_self_iff.mpr a
  rw [grade_difference,grade_difference,grade_difference,l,u]
  abel

theorem sigma_in_cutoff (k : ℕ) : v (sigma_polynomial (n:=n) (M:=M)).temperate ∈ P (2*k+2) := by
  induction k with
  | zero => exact real_trial_mem hν hg he sigma_polynomial
  | succ k ih =>
    rw [Nat.mul_succ]
    exact gibbs_polynomial_space_nested hν hg he _ ih

end
end SlabHeat3D
