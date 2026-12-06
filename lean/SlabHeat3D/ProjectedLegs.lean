import SlabHeat3D.ProjectedAscent
import SlabHeat3D.CubicInsertion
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
local notation "L" => generator ν g ε 0
variable (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "Q" => gibbsNextGrade (n:=n) (M:=M) hν hg he
local notation "π₁" => gibbsGradeProjection (n:=n) (M:=M) hν hg he
local notation "v" => realTrial hν hg he
local notation "ι₀" => Complex.ofRealCLM.compLpL 2 G
variable (hn : 0<n)

variable {ι : Type*} [DecidableEq ι]

include hn in
theorem projected_leg_ascent (s : Finset ι) (l : ι → Ph →L[ℝ] ℝ)
    {d : ℕ} (hd : s.card=d+2) {a : Ph → ℝ} (ha : Pol (d+2) a)
    (e : v ha.temperate=π₁ d (v (leg_product_degree s l).temperate)) :
    generatorBlock hν hg he (d+2) ha.temperate=
      (-ε) • ι₀ (π₁ (d+2) (v (cubic_insertion_degree s l).temperate)) := by
  have p : Pol (d+2) (fun x => ∏ i ∈ s, l i x) := hd ▸ leg_product_degree s l
  have g := raw_ascent_projection hν hg he hn p ha e
  have t : v (physical_quartic_ascent_degree p).temperate=
      v (cubic_insertion_degree s l).temperate := by
    apply Lp.ext
    filter_upwards [(physical_trial_L2 hν hg he (physical_quartic_ascent_degree p).temperate).coeFn_toLp,
      (physical_trial_L2 hν hg he (cubic_insertion_degree s l).temperate).coeFn_toLp] with x u w
    unfold realTrial
    rw [u,w,cubic_insertion_formula]
  rw [←t,←upper_block_quartic hν hg he p]
  exact congrArg (ι₀) g

include hn in
theorem projected_leg_realization (s : Finset ι) (l : ι → Ph →L[ℝ] ℝ)
    {d : ℕ} (hd : s.card=d+2) :
    ∃ a : Ph → ℝ, ∃ ha : Pol (d+2) a, v ha.temperate=π₁ d (v (leg_product_degree s l).temperate) ∧
      v ha.temperate ∈ Q d ∧
      generatorBlock hν hg he (d+2) ha.temperate=
        (-ε) • ι₀ (π₁ (d+2) (v (cubic_insertion_degree s l).temperate)) := by
  obtain ⟨a,ha,e,m⟩ := projected_polynomial_exists hν hg he d (v (leg_product_degree s l).temperate)
  exact ⟨a,ha,e,m,projected_leg_ascent hν hg he hn s l hd ha e⟩

end
end SlabHeat3D
