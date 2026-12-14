import SlabHeat3D.StaticPairBound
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

include hν hg dz ha green in
theorem separated_green (i j : I) (L : ℝ) (hl : L≤d i j) :
    K⁻¹ i j+(if i=j then (1:ℝ) else 0)≤(C+1)*Real.exp (-a*L) := by
  have b := (Finset.single_le_sum (f:=fun k => K⁻¹ i k*Real.exp (a*d i k))
    (fun k _ => mul_nonneg (bare_green_positive hν hg i k) (Real.exp_pos _).le)
    (Finset.mem_univ j)).trans (green i)
  rw [neg_mul,Real.exp_neg,←div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _),add_mul]
  have e := mul_le_mul_of_nonneg_left hl ha
  apply add_le_add ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr e)
    (bare_green_positive hν hg i j)).trans b)
  by_cases t : i=j
  · subst j
    rw [if_pos rfl,one_mul,Real.exp_le_one_iff]
    simpa [dz] using e
  · simp [t]

include hν hg he hc hh hd hf
theorem site_gradient_sizes (t : Finset α) (ht : t.card≤r) (i : I) :
    let f := fun x => ∏ j ∈ t,F j x
    let A := (t.filter (fun j => loc j=i)).card*B^t.card
    positionSize (μ h) f i≤A ∧ momentumSize (μ h) f i≤A := by
  have b := site_cost_nonneg ν hd r
  obtain ⟨p,q⟩ := site_coordinate_squares hν hg he c hc hh hd loc F hf t ht i
  exact ⟨Real.sqrt_le_iff.mpr ⟨by positivity,p⟩,Real.sqrt_le_iff.mpr ⟨by positivity,q⟩⟩

include flow dz ha hC green
/-- R21 §2 step 1. After R7's gradient covariance inequality and the
weighted row estimate used in R4 (28), the support charge is at most r². -/
theorem static_two_group_estimate (u v : Finset α) (hu : u.card≤r) (hv : v.card≤r)
    (huv : Disjoint u v) (L : ℝ) (sep : ∀ i ∈ u,∀ j ∈ v,L≤d (loc i) (loc j)) :
    |labelMoment (μ h) F (u ∪ v)-labelMoment (μ h) F u*labelMoment (μ h) F v|≤
      ((C+1)*(r:ℝ)^2)*Real.exp (-a*L)*B^(u.card+v.card) := by
  let f := fun x => ∏ j ∈ u,F j x
  let b := fun x => ∏ j ∈ v,F j x
  let A := fun i => (u.filter (fun j => loc j=i)).card*B^u.card
  let E := fun i => (v.filter (fun j => loc j=i)).card*B^v.card
  have nn := site_cost_nonneg ν hd r
  have g₁ := site_gradient_sizes hν hg he c hc hh hd loc F hf u hu
  have g₂ := site_gradient_sizes hν hg he c hc hh hd loc F hf v hv
  simp only [labelMoment,Finset.prod_union huv]
  apply (flow f b (label_product_growth (fun j => (hf j).growth) _)
    (label_product_growth (fun j => (hf j).growth) _)).trans
  have pair := support_pair_sum loc u v (fun i j => K⁻¹ i j+(if i=j then 1 else 0))
    (pow_nonneg nn u.card) (pow_nonneg nn v.card)
    (fun x hx y hy => separated_green hν hg d dz ha green _ _ L (sep x hx y hy))
  refine le_trans (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_)))
    (pair.trans ?_)
  · change _≤(K⁻¹ i j+(if i=j then 1 else 0))*A i*E j
    rw [add_mul,add_mul]
    have h₁ := bare_green_positive hν hg i j
    have h₂ : 0≤(if i=j then (1:ℝ) else 0) := by split <;> norm_num
    have na : 0≤A i := by unfold A; positivity
    apply add_le_add
    · exact mul_le_mul (mul_le_mul_of_nonneg_left (g₁ i).1 h₁) (g₂ j).1
        (Real.sqrt_nonneg _) (mul_nonneg h₁ na)
    · exact mul_le_mul (mul_le_mul_of_nonneg_left (g₁ i).2 h₂) (g₂ j).2
        (Real.sqrt_nonneg _) (mul_nonneg h₂ na)
  · rw [pow_add]
    have h₁ : (u.card:ℝ)≤r := by exact_mod_cast hu
    have h₂ : (v.card:ℝ)≤r := by exact_mod_cast hv
    calc
      _≤(C+1)*Real.exp (-a*L)*r*r*B^u.card*B^v.card := by gcongr
      _=_ := by ring


end
end SlabHeat3D.Bonded
