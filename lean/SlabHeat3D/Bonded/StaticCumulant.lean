import SlabHeat3D.StaticCumulant
import SlabHeat3D.Bonded.Base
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
import SlabHeat3D.Bonded.Slab
import SlabHeat3D.Bonded.SlabGreenComparison
import SlabHeat3D.Bonded.StaticInterpolation
import SlabHeat3D.Bonded.StaticNormalization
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
variable {α : Type*} [DecidableEq α] {s : Finset α}

include hν hg he hc hh

/-- R21 §2, step 2 before the lattice summation. Step 1 supplies the
two hypotheses on actual subset products uniformly along the path. -/
theorem static_cumulant_cluster (F : α → Ph → ℝ)
    (d : α → α → ℝ) (zero : ∀ i,d i i=0) (tri : ∀ i j k,d i k≤d i j+d j k)
    {x y : α} (hx : x ∈ s) (hy : y ∈ s) (hne : x≠y) (hd : 0≤d x y)
    {B D a : ℝ} (hB : 0≤B) (hD : 0≤D)
    (hm : ∀ t ⊆ s,|labelMoment (μ h) F t|≤B^t.card)
    (cov : ∀ u ⊆ s,∀ v ⊆ s,Disjoint u v → u.Nonempty → v.Nonempty →
      ∀ L : ℝ,(∀ i ∈ u,∀ j ∈ v,L≤d i j) →
      |labelMoment (μ h) F (u ∪ v)-labelMoment (μ h) F u*labelMoment (μ h) F v|≤
        D*Real.exp (-a*L)*B^(u.card+v.card)) :
    |jointCumulant (μ h) F s|≤(s.card:ℝ)^s.card*s.card.factorial*(s.card:ℝ)*
      (D*Real.exp (-a*(d x y/s.card)))*B^s.card := by
  letI := static_probability hν hg he c hc hh
  exact cumulant_two_group_bound _ (by simp [labelMoment]) d zero tri hx hy hne hd hB hD hm cov


end
end SlabHeat3D.Bonded
