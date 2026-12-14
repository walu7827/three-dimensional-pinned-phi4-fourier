import SlabHeat3D.StaticGradientBound
import SlabHeat3D.Bonded.Base
import SlabHeat3D.Bonded.BareHeatKernel
import SlabHeat3D.Bonded.Energy
import SlabHeat3D.Bonded.GibbsPositions
import SlabHeat3D.Bonded.GibbsSource
import SlabHeat3D.Bonded.GibbsTemperate
import SlabHeat3D.Bonded.GradientBarrier
import SlabHeat3D.Bonded.GradientComparison
import SlabHeat3D.Bonded.GradientCorrelation
import SlabHeat3D.Bonded.GradientCoupling
import SlabHeat3D.Bonded.GradientCovariance
import SlabHeat3D.Bonded.GradientCurve
import SlabHeat3D.Bonded.GradientDerivative
import SlabHeat3D.Bonded.GradientDrift
import SlabHeat3D.Bonded.GradientDriftAverage
import SlabHeat3D.Bonded.GradientDriftLimit
import SlabHeat3D.Bonded.GradientEnvelope
import SlabHeat3D.Bonded.GradientEvolution
import SlabHeat3D.Bonded.GradientExistence
import SlabHeat3D.Bonded.GradientGaussianStep
import SlabHeat3D.Bonded.GradientHeatLimit
import SlabHeat3D.Bonded.GradientInput
import SlabHeat3D.Bonded.GradientInvariance
import SlabHeat3D.Bonded.GradientMixCost
import SlabHeat3D.Bonded.GradientMixing
import SlabHeat3D.Bonded.GradientPair
import SlabHeat3D.Bonded.GradientPairContinuity
import SlabHeat3D.Bonded.GradientPath
import SlabHeat3D.Bonded.GradientPathMoments
import SlabHeat3D.Bonded.GradientRestart
import SlabHeat3D.Bonded.GradientShortBounds
import SlabHeat3D.Bonded.GradientStationary
import SlabHeat3D.Bonded.GradientTimeCost
import SlabHeat3D.Bonded.GradientTransition
import SlabHeat3D.Bonded.GradientWindow
import SlabHeat3D.Bonded.HartreePhysicalDrift
import SlabHeat3D.Bonded.HartreeSlab
import SlabHeat3D.Bonded.HeatScoreAverage
import SlabHeat3D.Bonded.HeatShiftParts
import SlabHeat3D.Bonded.HeatStaticParts
import SlabHeat3D.Bonded.HeatTrace
import SlabHeat3D.Bonded.HeatTransport
import SlabHeat3D.Bonded.HeatTransportBounds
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
local notation "Ph" => Phase n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "W" => Set.Icc (0:ℝ)

open ProbabilityTheory
open scoped NNReal ENNReal ContDiff
local notation "Ω" => GradientNoise n M
local notation "P" => gradientNoiseLaw n M
local notation "TG" => Function.HasTemperateGrowth
variable (c : Field n M) (hc : ∀ i,0≤c i) {h : ℝ} (hh : h ∈ W 1)
local notation "ρ" => staticLaw ν g ε c h
local notation "Y" => gradientState ν g ε c h
local notation "Z" => Measure.prod ρ P
local notation "γ" => gradientNormals n M
local notation "v" => gradientVectorPhase
local notation "J" => Set.Ioo (-1:ℝ) 1
local notation "Q" => Measure.prod (Measure.prod ρ γ) P
local notation "R" => heatScore ν g ε c h
local notation "U" => heatValue ν g ε c h

include hν hg he hc hh

/-- Weak full Laplacian in the proof of R7 (58), before cancellation
of the drift. The first derivative is moved to the Gibbs density and
the second is evaluated by the full Gaussian covariance. -/
theorem gradient_heat_limit : GradientHeatLimit ν g ε c h := by
  intro f l hf hl t _
  let G := fun r => -(∫ z,U f t r z*R l z.1.1 (v z.1.2) ∂Q)
  have z : G 0=0 := neg_eq_zero.mpr (heat_centered_score hν hg he c hc hh hf hl t)
  have d : HasDerivAt G
      (-diffusionRate ν g ε c h t f l t-diffusionDriftTerm ν g ε c h f l t) 0 := by
    rw [←heat_score_average hν hg he c hc hh hf hl t]
    obtain ⟨u,a⟩ := heat_transport_bounds hν hg he c hc hh hf t
    have k := heat_score_bound hν hg he c hc hh hl
    exact (heat_integral_derivative (heat_bound_mul u k) (heat_bound_mul a k)
      (fun y s => (heat_value_deriv hg he c hc hh hf t y s).mul_const _) (by norm_num : (0:ℝ) ∈ J)).neg
  have e := heat_amplitude_limit
    (fun _ hr => heat_correlation_derivative hν hg he c hc hh hf hl t hr) z d
  unfold gaussianCorrelation
  rw [mul_zero,Real.sqrt_zero]
  exact e

/-- The spatial estimate used in R21 §2, with no auxiliary hypothesis. -/
theorem static_gradient_covariance : GradientCovarianceBound ν g ρ :=
  gradient_covariance_of_heat hν hg he c hc hh (gradient_heat_limit hν hg he c hc hh)

end
end SlabHeat3D.Bonded
