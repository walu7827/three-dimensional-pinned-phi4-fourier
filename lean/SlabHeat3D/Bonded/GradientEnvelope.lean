import SlabHeat3D.GradientEnvelope
import SlabHeat3D.Bonded.Base
import SlabHeat3D.Bonded.BareHeatKernel
import SlabHeat3D.Bonded.Energy
import SlabHeat3D.Bonded.GibbsPositions
import SlabHeat3D.Bonded.GibbsSource
import SlabHeat3D.Bonded.GibbsTemperate
import SlabHeat3D.Bonded.GradientBarrier
import SlabHeat3D.Bonded.GradientComparison
import SlabHeat3D.Bonded.GradientCoupling
import SlabHeat3D.Bonded.GradientCovariance
import SlabHeat3D.Bonded.GradientCurve
import SlabHeat3D.Bonded.GradientDrift
import SlabHeat3D.Bonded.GradientEvolution
import SlabHeat3D.Bonded.GradientExistence
import SlabHeat3D.Bonded.GradientInput
import SlabHeat3D.Bonded.GradientMixCost
import SlabHeat3D.Bonded.GradientMixing
import SlabHeat3D.Bonded.GradientPair
import SlabHeat3D.Bonded.GradientPath
import SlabHeat3D.Bonded.GradientRestart
import SlabHeat3D.Bonded.GradientStationary
import SlabHeat3D.Bonded.GradientTimeCost
import SlabHeat3D.Bonded.GradientWindow
import SlabHeat3D.Bonded.HartreePhysicalDrift
import SlabHeat3D.Bonded.HartreeSlab
import SlabHeat3D.Bonded.IntegratedBareHeat
import SlabHeat3D.Bonded.LatticePolynomial
import SlabHeat3D.Bonded.Nonexplosion
import SlabHeat3D.Bonded.PotentialWork
import SlabHeat3D.Bonded.Preparation
import SlabHeat3D.Bonded.PreparedMoment
import SlabHeat3D.Bonded.QuarticHessian
import SlabHeat3D.Bonded.Slab
import SlabHeat3D.Bonded.SlabGreenComparison
import SlabHeat3D.Bonded.SlabHeatOrder
import SlabHeat3D.Bonded.SlabParabolic
import SlabHeat3D.Bonded.SlabStiffnessRows
import SlabHeat3D.Bonded.StaticInterpolation
import SlabHeat3D.Bonded.StaticNormalization
import SlabHeat3D.Bonded.StaticParts
import SlabHeat3D.Bonded.StaticScore
import SlabHeat3D.Bonded.SupportPairs
import SlabHeat3D.Bonded.Trajectory
namespace SlabHeat3D.Bonded
open Finset Matrix Filter MeasureTheory Set
open scoped Matrix Real Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
variable [BondWeights n]
local notation "I" => Site n M
local notation "Conf" => Field n M
local notation "Ph" => Phase n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "W" => Set.Icc (0:ℝ)

open ProbabilityTheory
open scoped NNReal ENNReal ContDiff
local notation "TG" => Function.HasTemperateGrowth
variable (c : Field n M) (hc : ∀ i,0≤c i) {h : ℝ} (hh : h ∈ W 1)
local notation "ρ" => staticLaw ν g ε c h
local notation "b" => gradientDrift ν g ε c h

variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [IsFiniteMeasure μ] {A : Z → ℝ}

theorem moment_drift_bound (a : MomentBound μ A) :
    ∃ B,MomentBound μ B ∧ ∀ z x,‖x‖≤A z → ‖b x‖≤B z := by
  obtain ⟨B,d,e⟩ := moment_test_bound a (static_energy_growth ν g ε c h)
  refine ⟨B,d,fun z x hx => ?_⟩
  have t (v : Ph) (hv : ‖v‖≤1) : ‖-fderiv ℝ (staticEnergy ν g ε c h) x v‖≤B z := by
    rw [norm_neg]
    exact ((fderiv ℝ (staticEnergy ν g ε c h) x).le_opNorm v).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hv).trans (e z x hx).2)
  rw [Prod.norm_def]
  exact max_le ((pi_norm_le_iff_of_nonneg (d.pos z)).mpr fun i => t _ (phase_unit_bounds i).1)
    ((pi_norm_le_iff_of_nonneg (d.pos z)).mpr fun i => t _ (phase_unit_bounds i).2)

include hν hg he hc hh in
theorem static_norm_moments : MomentBound ρ (fun x => ‖x‖) := by
  have a : MomentBound ρ mixRadius :=
    ⟨mix_radius_growth.1.continuous.measurable,fun x => (norm_nonneg x).trans (mix_radius_bound x),
      fun k => static_integrable hν hg he c hc hh (mix_radius_growth.pow k)⟩
  exact moment_smaller a measurable_id.norm norm_nonneg mix_radius_bound

end
end SlabHeat3D.Bonded
