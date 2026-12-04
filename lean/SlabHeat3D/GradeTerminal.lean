import SlabHeat3D.GradeCutoffs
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
local notation "Ph" => Phase n M
local notation "Pol" => ParityPolynomial (Phase n M)
local notation "G" => gibbs n M ν g ε
local notation "R" => Lp ℝ 2 G
variable (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "Q" => gibbsNextGrade (n:=n) (M:=M) hν hg he
local notation "π₁" => gibbsGradeProjection (n:=n) (M:=M) hν hg he
local notation "T" => trialVector hν hg he
local notation "v" => realTrial hν hg he
local notation "ι₀" => Complex.ofRealCLM.compLpL 2 G
variable (hn : 0<n)
local notation "F" => sourceFunctional (M:=M) hν hg he hn

include hν hg he hn in
theorem trial_source_zero_time {a : Ph → ℝ} (ha : HasTemperateGrowth a) :
    F 0 (T ha)=(⟪v sigma_polynomial.temperate,v ha⟫_ℝ:ℂ) := by
  have e : ((T ha) : Ph → ℂ)=ᵐ[G] (fun x => (a x:ℂ)+((0:ℝ):ℂ)*Complex.I) := by
    simpa only [Complex.ofReal_zero,zero_mul,add_zero] using
      ((physical_trial_L2 hν hg he ha).ofReal (K:=ℂ)).coeFn_toLp
  rw [functional_components hν hg he hn ha (HasTemperateGrowth.const 0) e le_rfl,
    physical_micro_pair_zero hν hg he sigma_phase_continuous.measurable ha.1.continuous.measurable,
    real_trial_inner]
  simp [microPair]

include hn in
theorem high_trial_terminal {k : ℕ} {a : Ph → ℝ} (ha : HasTemperateGrowth a)
    (m : v ha ∈ Q (2*k+2)) : F 0 (T ha)=0 := by
  rw [trial_source_zero_time hν hg he hn ha,
    Submodule.inner_right_of_mem_orthogonal (sigma_in_cutoff hν hg he k) m.2,Complex.ofReal_zero]

include hn in
theorem grade_terminal {k : ℕ} {x : R} (m : x ∈ Q (2*k+2)) :
    F 0 (ι₀ x)=0 := by
  obtain ⟨a,e⟩ := m.1
  have ha : Pol (2*k+2+2) a.val := a.property
  change v ha.temperate=x at e
  subst x
  rw [real_trial_complex]
  exact high_trial_terminal hν hg he hn ha.temperate m

include hn in
theorem projected_terminal (k : ℕ) (x : R) :
    F 0 (ι₀ (π₁ (2*k+2) x))=0 :=
  grade_terminal hν hg he hn (k:=k) (Submodule.starProjection_apply_mem _ _)

end
end SlabHeat3D
