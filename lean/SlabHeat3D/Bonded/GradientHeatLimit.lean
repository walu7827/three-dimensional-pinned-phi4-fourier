import SlabHeat3D.GradientHeatLimit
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
local notation "Conf" => Field n M
local notation "Ph" => Phase n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "W" => Set.Icc (0:ℝ)

open ProbabilityTheory
open scoped NNReal ENNReal ContDiff
local notation "TG" => Function.HasTemperateGrowth
variable (c : Field n M) (hc : ∀ i,0≤c i) {h : ℝ} (hh : h ∈ W 1)
local notation "ρ" => staticLaw ν g ε c h
local notation "A" => gradientTransition ν g ε c h

/-- Weak Laplacian term left in R7 (58). For the transported test the
Gibbs integration by parts must give minus the gradient pairing minus
the drift term. Only a Gaussian translation acts over the short interval. -/
def GradientHeatLimit (ν g ε : ℝ) (c : Conf) (h : ℝ) : Prop :=
  ∀ (f l : Ph → ℝ),TG f → TG l → ∀ t : ℝ≥0,0<t →
    Tendsto (fun s : ℝ =>
      (gaussianCorrelation ν g ε c h f l t s-gaussianCorrelation ν g ε c h f l t 0)/s)
      (𝓝[>] 0) (𝓝 (-diffusionRate ν g ε c h t f l t-diffusionDriftTerm ν g ε c h f l t))

include hν hg he hc hh
theorem gradient_short_of_heat (heat : GradientHeatLimit ν g ε c h) :
    GradientShortLimit ν g ε c h := by
  intro f l hf hl t ht
  have z : A f l t 0=gaussianCorrelation ν g ε c h f l t 0 := by
    rw [←translated_eq_gaussian hν hg he c hc hh hf hl t le_rfl]
    unfold gradientTransition translatedCorrelation
    simp only [gradient_state_zero hg he c hc hh,gradientTranslation,sub_self,add_zero]
  have a := (diffusion_drift_average hν hg he c hc hh hf hl t).add (heat f l hf hl t ht)
  rw [add_comm,sub_add_cancel] at a
  apply a.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [translated_eq_gaussian hν hg he c hc hh hf hl t (le_of_lt (show 0<s from hs)),z]
  ring

/-- In particular no independent assumption on stationarity remains. -/
theorem gradient_covariance_of_heat (heat : GradientHeatLimit ν g ε c h) :
    GradientCovarianceBound ν g ρ :=
  gradient_covariance_of_short_limit hν hg he c hc hh
    (gradient_short_of_heat hν hg he c hc hh heat)

end
end SlabHeat3D.Bonded
