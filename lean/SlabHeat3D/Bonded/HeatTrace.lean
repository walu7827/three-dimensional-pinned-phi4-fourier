import SlabHeat3D.HeatTrace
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
import SlabHeat3D.Bonded.HeatStaticParts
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
local notation "Ph" => Phase n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "W" => Set.Icc (0:ℝ)

open ProbabilityTheory
open scoped NNReal ENNReal ContDiff
variable (c : Field n M) (hc : ∀ i,0≤c i) {h : ℝ} (hh : h ∈ W 1)
local notation "b" => gradientDrift ν g ε c h
local notation "γ" => gradientNormals n M
local notation "v" => gradientVectorPhase
local notation "H" => staticEnergy ν g ε c h

theorem phase_drift_trace (f l : Ph → ℝ) (x : Ph) :
    (∫ a,fderiv ℝ f x (v a)*(l x*fderiv ℝ H x (v a)) ∂γ)=
      -(fderiv ℝ f x (b x)*l x) := by
  simp_rw [mul_left_comm (fderiv ℝ f x _) (l x)]
  rw [integral_const_mul,phase_normal_quadratic,Fintype.sum_prod_type,Fintype.sum_bool,
    fderiv_phase_sum f x (b x)]
  have e (i : I) : fderiv ℝ f x (phaseUnit (false,i))*fderiv ℝ H x (phaseUnit (false,i))=
      -( (b x).1 i*positionD i f x) := by
    change positionD i f x*positionD i H x= -(-positionD i H x*positionD i f x)
    ring
  have p (i : I) : fderiv ℝ f x (phaseUnit (true,i))*fderiv ℝ H x (phaseUnit (true,i))=
      -( (b x).2 i*momentumD i f x) := by
    change momentumD i f x*momentumD i H x= -(-momentumD i H x*momentumD i f x)
    ring
  simp_rw [e,p,Finset.sum_neg_distrib]
  ring

end
end SlabHeat3D.Bonded
