import SlabHeat3D.SlabRankDecay
import SlabHeat3D.Bonded.Base
import SlabHeat3D.Bonded.BareGreen
import SlabHeat3D.Bonded.Energy
import SlabHeat3D.Bonded.GibbsPositions
import SlabHeat3D.Bonded.GibbsSource
import SlabHeat3D.Bonded.GibbsTemperate
import SlabHeat3D.Bonded.HartreePhysicalDrift
import SlabHeat3D.Bonded.HartreeSlab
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
import SlabHeat3D.Bonded.SlabStiffnessRows
import SlabHeat3D.Bonded.SlabWeightedGreen
import SlabHeat3D.Bonded.StaticCumulant
import SlabHeat3D.Bonded.StaticEvenMoments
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
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
open scoped Matrix
variable {n M : ℕ} [NeZero M]
variable [BondWeights n]
local notation "I" => Site n M
local notation "Ph" => Phase n M
local notation "Conf" => Field n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "G" => gibbs n M ν g ε
local notation "K" => hartreeMatrix ν g 0 (0 : Field n M)
local notation "J₀" => Set.Icc (0:ℝ) 1
local notation "TG" => Function.HasTemperateGrowth
variable (c : Field n M) (hc : ∀ i,0≤c i) {h : ℝ} (hh : h ∈ J₀)
local notation "w" => staticWeight ν g ε c
local notation "Z" => staticMass ν g ε c
local notation "μ" => staticLaw ν g ε c
variable {α : Type*} [DecidableEq α] {D : ℝ} (hd : 0≤D)
variable (loc : α → Site n M) (F : α → Phase n M → ℝ) (hf : ∀ i,SiteTest (loc i) D (F i))
variable (s : Finset α) {r : ℕ} (hr : s.card≤r)
variable (flow : GradientCovarianceBound ν g (staticLaw ν g ε c h))

include hν hg he hc hh hd hf flow
/-- R21 §2 with the actual weighted row bound. Only the R7 gradient
covariance estimate is still an analytic input. -/
theorem slab_rank_decay {x y : α} (hx : x ∈ s) (hy : y ∈ s) (hne : x≠y) :
    |jointCumulant (μ h) F s|≤rankPrefactor ν g D s.card*
      Real.exp (-slabDecayRate ν g*(slabDistance (loc x) (loc y)/s.card)) :=
  static_rank_cluster hν hg he c hc hh hd loc F hf s flow slabDistance slab_distance_self
    (slab_decay_pos hν hg).le (slab_green_bound_pos hν hg).le
    (slab_green_weighted_row hν hg (le_refl (0:ℝ)) (v:=0) (fun _ => le_rfl))
    slab_distance_triangle hx hy hne (slab_distance_nonneg _ _)

end
end SlabHeat3D.Bonded
