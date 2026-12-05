import SlabHeat3D.AfterDiagonal
import SlabHeat3D.DeepGradeTests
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
include hν hg he

theorem remaining_pair {O : S →ₗ[ℂ] (Ph → ℂ)} (ho : ∀ H,IsGibbsGrade B γ H.val (O H))
    {K Q : S} {A : Matrix I I ℝ} {u p : Ph → ℂ}
    (hu : IsGibbsGrade B γ (raisedTensor A K).val u) (hp : p ∈ phasePolys n M k) :
    (∫ x,conj (p x)*afterDiagonal ν g ε (O K) u (O Q) x ∂γ)=
      ∫ x,conj (p x)*L (O K) x ∂γ := by
  rw [after_diagonal_test hν hg he (grade_growth (ho K)) (grade_growth hu)
    (grade_growth (ho Q)) (phase_polys_growth hp) (hu.2 (phase_polys_mono (by omega) hp)).2,
    ((ho Q).2 hp).2,sub_zero]

/-- The remaining function is precisely one true Gibbs grade, with
a symmetric coefficient. This is equality on all of phase space. -/
theorem three_gibbs_grades (hn : 0<n) (A : Matrix I I ℝ) (inv : A*B=1)
    {O : symmetricTensors J (k+3) →ₗ[ℂ] (Ph → ℂ)}
    (ho : ∀ H,IsGibbsGrade B γ H.val (O H)) {K Q : symmetricTensors J (k+3)}
    (proj : IsDiagonalOutput ν g ε O K Q) {u : Ph → ℂ}
    (hu : IsGibbsGrade B γ (raisedTensor A K).val u) :
    ∃ D : symmetricTensors J (k+1),IsGibbsGrade B γ D.val (afterDiagonal ν g ε (O K) u (O Q)) := by
  have low := after_diagonal_two_lower hν hg he A inv ho proj hu
  obtain ⟨D,t⟩ := phase_top_split A inv low
  refine ⟨D,t,?_⟩
  intro p hp
  refine ⟨tempered_pair_integrable hν hg he (phase_polys_growth hp) (phase_polys_growth low),?_⟩
  exact (remaining_pair hν hg he (Q:=Q) ho hu (phase_polys_mono (by omega) hp)).trans
    (action_no_deep_grade hν hg he hn (ho K) hp).2

/-- The constant output vanishes since L*1=0. For j=1 there
is no lower grade and for j=2 the candidate is just a constant. -/
theorem bottom_grades (hn : 0<n) (A : Matrix I I ℝ) (inv : A*B=1)
    {O : S →ₗ[ℂ] (Ph → ℂ)} (ho : ∀ H,IsGibbsGrade B γ H.val (O H))
    {K Q : S} (proj : IsDiagonalOutput ν g ε O K Q) {u : Ph → ℂ}
    (hu : IsGibbsGrade B γ (raisedTensor A K).val u) (bottom : k+1≤2) :
    afterDiagonal ν g ε (O K) u (O Q)=0 := by
  let d := afterDiagonal ν g ε (O K) u (O Q)
  have low : d ∈ phasePolys n M 0 := by
    unfold d
    cases k with
    | zero => exact (after_diagonal_low hν hg he A inv ho proj hu).2
    | succ k =>
      have e : k=0 := by omega
      subst k
      exact after_diagonal_two_lower hν hg he A inv ho proj hu
  have t := phase_polys_growth low
  have z : phasePolys n M 0 ≤ orthogonalTests γ d := by
    apply phase_polys_le_of_slots B A inv
    intro l hl a
    have e : l=0 := by omega
    subst l
    simp only [slotWeight,univ_eq_empty,prod_empty,Complex.ofReal_one]
    have p : (fun _ : Ph => (1:ℂ)) ∈ phasePolys n M k := by
      simpa using (show (fun _ : Ph => ((1:ℝ):ℂ)) ∈ phasePolys n M k from
        Submodule.subset_span ⟨0,Nat.zero_le _,_,ParityPolynomial.const 1,rfl⟩)
    refine ⟨tempered_pair_integrable hν hg he (phase_polys_growth p) t,?_⟩
    have w := remaining_pair hν hg he (Q:=Q) ho hu p
    simp only [map_one,one_mul] at w
    simp only [map_one,one_mul]
    exact w.trans (action_no_constant hν hg he hn (grade_growth (ho K)))
  exact zero_of_self_test hν hg he t (z low).2

end
end SlabHeat3D
