import SlabHeat3D.StaticRankBounds
import SlabHeat3D.Bonded.Base
import SlabHeat3D.Bonded.BareGreen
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
import SlabHeat3D.Bonded.SiteTestMoments
import SlabHeat3D.Bonded.Slab
import SlabHeat3D.Bonded.SlabDistance
import SlabHeat3D.Bonded.SlabGreenComparison
import SlabHeat3D.Bonded.SlabGreenStep
import SlabHeat3D.Bonded.SlabHeatOrder
import SlabHeat3D.Bonded.SlabParabolic
import SlabHeat3D.Bonded.SlabRankDecay
import SlabHeat3D.Bonded.SlabStiffnessRows
import SlabHeat3D.Bonded.SlabWeightedGreen
import SlabHeat3D.Bonded.StaticCumulant
import SlabHeat3D.Bonded.StaticEvenMoments
import SlabHeat3D.Bonded.StaticGradientBound
import SlabHeat3D.Bonded.StaticInterpolation
import SlabHeat3D.Bonded.StaticMaximum
import SlabHeat3D.Bonded.StaticNormalization
import SlabHeat3D.Bonded.StaticPairBound
import SlabHeat3D.Bonded.StaticParts
import SlabHeat3D.Bonded.StaticRankCluster
import SlabHeat3D.Bonded.StaticScore
import SlabHeat3D.Bonded.SubsetGradients
import SlabHeat3D.Bonded.SubsetSquares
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

open scoped NNReal
variable {α β : Type*} [DecidableEq α] [DecidableEq β] [Fintype β]
variable (hs : 3*ε<ν^4) {h : ℝ} (hh : h ∈ W 1) {D : ℝ} (hd : 0≤D)
local notation "v" => hartreeProfile n M hν hg he hs
local notation "ρ" => staticLaw ν g ε v
local notation "E" => max D (1+6*(1/ν^2))
variable (s : Finset α) (x : α) (e : β ↪ α)
    (labels : s.erase x=Finset.univ.map e) (hx : x ∈ s)

include hν hg he hh hd in
theorem static_rank_decay (c : Conf) (hc : ∀ i,0≤c i) (loc : α → I)
    (F : α → Ph → ℝ) (hf : ∀ i,SiteTest (loc i) D (F i))
    {a y : α} (ha : a ∈ s) (hy : y ∈ s) (hne : a≠y) :
    |jointCumulant (staticLaw ν g ε c h) F s|≤rankPrefactor ν g D s.card*
      Real.exp (-slabDecayRate ν g*(slabDistance (loc a) (loc y)/s.card)) :=
  slab_rank_decay hν hg he c hc hh hd loc F hf s
    (static_gradient_covariance hν hg he c hc hh) ha hy hne

end
end SlabHeat3D.Bonded
