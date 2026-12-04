import SlabHeat3D.GradeMatrix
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
local notation "P" => gibbsPolynomialSpace (n:=n) (M:=M) hν hg he
local notation "Q" => gibbsNextGrade (n:=n) (M:=M) hν hg he
local notation "π₁" => gibbsGradeProjection (n:=n) (M:=M) hν hg he
local notation "C" => gibbsPolynomialCutoff (n:=n) (M:=M) hν hg he
local notation "v" => realTrial hν hg he
variable (hn : 0<n)

local notation "genV" => (fun {a : Ph → ℝ} (h : HasTemperateGrowth a) =>
  v (physical_trial_generator_temperate ν g ε 0 h))

include hn in
theorem generator_inner_transfer {a b c y : Ph → ℝ}
    (ha : HasTemperateGrowth a) (hb : HasTemperateGrowth b) (hc : HasTemperateGrowth c)
    (hy : HasTemperateGrowth y) (e : v ha-v hb=v hc) :
    ⟪v hy,genV ha-genV hb⟫_ℝ=⟪v hy,genV hc⟫_ℝ := by
  have j := momentum_reverse_temperate (n:=n) (M:=M)
  have q := (physical_trial_generator_temperate ν g ε 0 (hy.comp j)).comp j
  have t {f : Ph → ℝ} (h : HasTemperateGrowth f) :
      ⟪v hy,genV h⟫_ℝ=⟪v q,v h⟫_ℝ := by
    rw [real_trial_inner,real_trial_inner]
    exact real_generator_adjoint hν hg he hn hy h
  rw [inner_sub_right,t ha,t hb,t hc,←inner_sub_right,e]

/- Removing the full interacting lower projection from the input does
not affect the next upward block. This includes all lower contractions. -/
include hn in
theorem raw_ascent_projection {d : ℕ} {a b : Ph → ℝ} (ha : Pol (d+2) a) (hb : Pol (d+2) b)
    (e : v hb.temperate=π₁ d (v ha.temperate)) :
    π₁ (d+2) (genV hb.temperate)=π₁ (d+2) (genV ha.temperate) := by
  have l : v ha.temperate-v hb.temperate ∈ P d := by
    have q : π₁ d (v ha.temperate)=v ha.temperate-C d (v ha.temperate) :=
      gibbs_project_next_grade hν hg he ha
    rw [e,q,sub_sub_cancel]
    exact Submodule.starProjection_apply_mem _ _
  obtain ⟨c,u⟩ := l
  have hc : Pol d c.val := c.property
  have m : genV hc.temperate ∈ P (d+2) :=
    real_trial_mem hν hg he (physical_generator_degree ν g ε 0 hc)
  have o (y : R) (hy : y ∈ Q (d+2)) :
      ⟪y,genV ha.temperate-genV hb.temperate⟫_ℝ=0 := by
    obtain ⟨f,w⟩ := hy.1
    have hf : Pol (d+2+2) f.val := f.property
    change v hf.temperate=y at w
    subst y
    rw [generator_inner_transfer hν hg he hn ha.temperate hb.temperate hc.temperate
      hf.temperate u.symm]
    exact Submodule.inner_left_of_mem_orthogonal m hy.2
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (show π₁ (d+2) (genV hb.temperate) ∈ Q (d+2) from Submodule.starProjection_apply_mem _ _)
  intro y hy
  have t := o y hy
  rw [inner_sub_right] at t
  rw [real_inner_comm,inner_sub_right]
  rw [grade_pair hν hg he hy]
  exact t

end
end SlabHeat3D
