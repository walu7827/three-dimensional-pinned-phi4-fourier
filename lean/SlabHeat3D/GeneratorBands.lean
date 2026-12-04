import SlabHeat3D.GradeAdjoint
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
local notation "H" => Lp ℂ 2 G
variable (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "Q" => gibbsNextGrade (n:=n) (M:=M) hν hg he
local notation "π₁" => gibbsGradeProjection (n:=n) (M:=M) hν hg he
local notation "J" => generatedVector hν hg he
local notation "v" => realTrial hν hg he
local notation "ι₀" => Complex.ofRealCLM.compLpL 2 G
variable (hn : 0<n)

def generatorBlock (d : ℕ) {a : Ph → ℝ} (ha : HasTemperateGrowth a) : H :=
  ι₀ (π₁ d (v (physical_trial_generator_temperate ν g ε 0 ha)))

theorem upper_block_quartic {d : ℕ} {a : Ph → ℝ} (ha : Pol d a) :
    generatorBlock hν hg he d ha.temperate =
      (-ε) • ι₀ (π₁ d (v (physical_quartic_ascent_degree ha).temperate)) := by
  have b := physical_harmonic_generator_degree ν g 0 ha
  have c := physical_quartic_ascent_degree ha
  have e : v (physical_trial_generator_temperate ν g ε 0 ha.temperate)=
      v b.temperate-ε • v c.temperate := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (v b.temperate) (ε • v c.temperate),
      Lp.coeFn_smul ε (v c.temperate),
      (physical_trial_L2 hν hg he (physical_trial_generator_temperate ν g ε 0 ha.temperate)).coeFn_toLp,
      (physical_trial_L2 hν hg he b.temperate).coeFn_toLp,
      (physical_trial_L2 hν hg he c.temperate).coeFn_toLp] with x u w l f t
    rw [u,Pi.sub_apply,w,Pi.smul_apply,smul_eq_mul]
    unfold realTrial
    rw [l,f,t,physical_generator_quartic_split]
  have z : π₁ d (v b.temperate)=0 := gibbs_next_grade_kills_lower hν hg he b
  unfold generatorBlock
  rw [e,map_sub,z,map_smul,zero_sub,map_neg,map_smul,neg_smul]

include hn in
theorem generator_three_blocks {d : ℕ} {a : Ph → ℝ} (ha : Pol (d+4) a)
    (m : v ha.temperate ∈ Q (d+2)) :
    J ha.temperate=generatorBlock hν hg he d ha.temperate+
      generatorBlock hν hg he (d+2) ha.temperate+
      generatorBlock hν hg he (d+4) ha.temperate := by
  have e := three_grade_split hν hg he (d:=d)
    (real_trial_mem hν hg he (physical_generator_degree ν g ε 0 ha))
    (generator_no_deep_return hν hg he hn ha m)
  have t := congrArg (ι₀) e
  rw [real_trial_complex,map_add,map_add] at t
  exact t

theorem projected_polynomial_exists (d : ℕ) (x : R) :
    ∃ a : Ph → ℝ, ∃ ha : Pol (d+2) a, v ha.temperate=π₁ d x ∧ v ha.temperate ∈ Q d := by
  have m : π₁ d x ∈ Q d := Submodule.starProjection_apply_mem _ _
  obtain ⟨a,e⟩ := m.1
  refine ⟨a.val,a.property,e,?_⟩
  change polynomialInGibbs hν hg he (d+2) a ∈ Q d
  rw [e]
  exact m

end
end SlabHeat3D
