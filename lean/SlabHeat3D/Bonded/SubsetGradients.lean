import SlabHeat3D.SubsetGradients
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
import SlabHeat3D.Bonded.SiteTestMoments
import SlabHeat3D.Bonded.Slab
import SlabHeat3D.Bonded.SlabGreenComparison
import SlabHeat3D.Bonded.StaticCumulant
import SlabHeat3D.Bonded.StaticEvenMoments
import SlabHeat3D.Bonded.StaticInterpolation
import SlabHeat3D.Bonded.StaticMaximum
import SlabHeat3D.Bonded.StaticNormalization
import SlabHeat3D.Bonded.StaticParts
import SlabHeat3D.Bonded.StaticScore
import SlabHeat3D.Bonded.SubsetSquares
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

omit [DecidableEq α] in
private theorem sum_second_moment {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    (t : Finset α) (f : α → Ω → ℝ) {A : ℝ}
    (hi : ∀ j ∈ t,Integrable (fun x => f j x^2) ρ)
    (hs : Integrable (fun x => (∑ j ∈ t,f j x)^2) ρ)
    (hb : ∀ j ∈ t,(∫ x,f j x^2 ∂ρ)≤A^2) :
    (∫ x,(∑ j ∈ t,f j x)^2 ∂ρ)≤(t.card*A)^2 := by
  have a := integral_mono hs ((integrable_finset_sum _ hi).const_mul (t.card:ℝ))
    (fun x => by simpa using t.sum_mul_sq_le_sq_mul_sq (fun _ => (1:ℝ)) (fun j => f j x))
  rw [integral_const_mul,integral_finset_sum _ hi] at a
  apply a.trans
  have b := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hb) (Nat.cast_nonneg (α:=ℝ) t.card)
  simp only [Finset.sum_const,nsmul_eq_mul] at b
  linarith only [b]

include hν hg he hc hh hd hf hr

/-- One differentiated label costs the same as the original label.
This form keeps individual support pairs available in the covariance estimate. -/
theorem marked_product_square (j : α) (v : Ph) (hv : siteSpeed (loc j) v≤1) :
    (∫ x,(∏ i ∈ s,markDerivative F j v i x)^2 ∂μ h)≤(B^s.card)^2 :=
  subset_square_bound hν hg he c hc hh hd loc _ s hr
    (marked_growth loc F hf j v) (marked_value loc F hf j v hv)

/-- R21 §2, step 1. Both phase coordinate directions at a site satisfy
the hypotheses. Only labels located there contribute to the derivative. -/
theorem site_derivative_square (l : I) (v : Ph) (hl : siteSpeed l v≤1)
    (hv : ∀ i,i≠l → siteSpeed i v=0) :
    (∫ x,(fderiv ℝ (fun y => ∏ i ∈ s,F i y) x v)^2 ∂μ h)≤
      ((s.filter (fun j => loc j=l)).card*B^s.card)^2 := by
  let t := s.filter (fun j => loc j=l)
  let f := fun j x => ∏ i ∈ s,markDerivative F j v i x
  have ht (j) : TG (f j) := label_product_growth (marked_growth loc F hf j v) s
  have hs := Function.HasTemperateGrowth.sum (s:=t) (f:=f) (fun j _ => ht j)
  simp_rw [site_product_direction loc F hf s l v hv]
  apply sum_second_moment t f (fun j _ =>
    static_integrable hν hg he c hc hh ((ht j).pow 2))
    (static_integrable hν hg he c hc hh (hs.pow 2))
  intro j hj
  apply marked_product_square hν hg he c hc hh hd loc F hf s hr j v
  rwa [(Finset.mem_filter.mp hj).2]

theorem site_coordinate_squares (l : I) :
    let C := ((s.filter (fun j => loc j=l)).card*B^s.card)^2
    (∫ x,(positionD l (fun y => ∏ i ∈ s,F i y) x)^2 ∂μ h)≤C ∧
    (∫ x,(momentumD l (fun y => ∏ i ∈ s,F i y) x)^2 ∂μ h)≤C := by
  exact ⟨site_derivative_square hν hg he c hc hh hd loc F hf s hr l (Pi.single l 1,0)
    (by simp [siteSpeed]) (by intro i hi; simp [siteSpeed,hi]),
    site_derivative_square hν hg he c hc hh hd loc F hf s hr l (0,Pi.single l 1)
    (by simp [siteSpeed]) (by intro i hi; simp [siteSpeed,hi])⟩


end
end SlabHeat3D.Bonded
