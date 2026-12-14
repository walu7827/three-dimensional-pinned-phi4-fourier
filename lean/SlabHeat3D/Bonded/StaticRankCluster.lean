import SlabHeat3D.StaticRankCluster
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
import SlabHeat3D.Bonded.SlabGreenComparison
import SlabHeat3D.Bonded.StaticCumulant
import SlabHeat3D.Bonded.StaticEvenMoments
import SlabHeat3D.Bonded.StaticInterpolation
import SlabHeat3D.Bonded.StaticMaximum
import SlabHeat3D.Bonded.StaticNormalization
import SlabHeat3D.Bonded.StaticPairBound
import SlabHeat3D.Bonded.StaticParts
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
local notation "B" => siteMomentCost ν D r
variable (flow : GradientCovarianceBound ν g (staticLaw ν g ε c h))
variable (d : Site n M → Site n M → ℝ) (dz : ∀ i,d i i=0)
variable {a C : ℝ} (ha : 0≤a) (hC : 0≤C)
variable (green : ∀ i, (∑ j,(hartreeMatrix ν g 0 (0 : Field n M))⁻¹ i j*
    Real.exp (a*d i j))≤C)

include hν hg he hc hh hd hf flow dz ha hC green
/-- R21 §2 before the pinned-site sum. The moment and subset covariance
hypotheses of static_cumulant_cluster are discharged here. The actual
R7 gradient flow and R4 weighted Green row inequalities are still inputs. -/
theorem static_rank_cluster (tri : ∀ i j k,d i k≤d i j+d j k)
    {x y : α} (hx : x ∈ s) (hy : y ∈ s) (hne : x≠y) (hxy : 0≤d (loc x) (loc y)) :
    |jointCumulant (μ h) F s|≤
      (rankBase ν D C*(s.card:ℝ)^7)^s.card*Real.exp (-a*(d (loc x) (loc y)/s.card)) := by
  have t := static_cumulant_cluster hν hg he c hc hh F
    (fun i j => d (loc i) (loc j)) (fun i => dz _) (fun i j k => tri _ _ _)
    hx hy hne hxy (site_cost_nonneg ν hd s.card)
    (show 0≤(C+1)*(s.card:ℝ)^2 by positivity)
    (fun u hu => site_subset_moment hν hg he c hc hh hd loc F hf u (Finset.card_le_card hu))
    (a:=a) (fun u hu v hv huv _ _ L sep =>
      static_two_group_estimate hν hg he c hc hh hd loc F hf flow d dz ha hC green u v
        (Finset.card_le_card hu) (Finset.card_le_card hv) huv L sep)
  apply t.trans
  have p := rank_cost_bound ν hd hC (Finset.card_pos.mpr ⟨x,hx⟩)
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right p (Real.exp_pos _).le)


end
end SlabHeat3D.Bonded
