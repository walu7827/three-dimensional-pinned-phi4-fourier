import SlabHeat3D.SubsetSquares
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

private theorem mean_square_bound {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    [IsProbabilityMeasure ρ] {f : Ω → ℝ} (a : Integrable f ρ)
    (b : Integrable (fun x => f x^2) ρ) :
    (∫ x,f x ∂ρ)^2≤∫ x,f x^2 ∂ρ := by
  let m := ∫ x,f x ∂ρ
  have t : 0≤∫ x,(f x^2-2*m*f x)+m^2 ∂ρ := integral_nonneg
    (fun x => by change (0:ℝ)≤f x^2-2*m*f x+m^2; nlinarith only [sq_nonneg (f x-m)])
  have d : Integrable (fun x => f x^2-2*m*f x) ρ := b.sub (a.const_mul _)
  rw [integral_add d (integrable_const _),integral_sub b (a.const_mul _),
    integral_const_mul,integral_const,probReal_univ,one_smul] at t
  unfold m at t
  linarith only [t]

include hν hg he hc hh hd hr in
theorem subset_square_bound (ht : ∀ i,TG (F i))
    (hv : ∀ i,∀ x,|F i x|≤D*siteRadius (loc i) x^4) :
    (∫ x,(∏ i ∈ s,F i x)^2 ∂μ h)≤((siteMomentCost ν D r)^s.card)^2 := by
  rcases s.eq_empty_or_nonempty with e|hn
  · letI := static_probability hν hg he c hc hh
    simp [e]
  have hi (i) : Integrable (fun x => |F i x^2|^s.card) (μ h) := by
    simp_rw [abs_of_nonneg (sq_nonneg (_ : ℝ)),←pow_mul]
    exact static_integrable hν hg he c hc hh ((ht i).pow _)
  have hb (i) : (∫ x,|F i x^2|^s.card ∂μ h)≤((siteMomentCost ν D r)^s.card)^2 := by
    simp_rw [abs_of_nonneg (sq_nonneg (_ : ℝ)),←pow_mul]
    rw [Nat.mul_comm s.card 2]
    exact local_even_bound hν hg he c hc hh hd (ht i) (hv i) hr
  have hp : Integrable (fun x => ∏ i ∈ s,F i x^2) (μ h) := by
    simp_rw [Finset.prod_pow]
    exact static_integrable hν hg he c hc hh ((label_product_growth ht s).pow _)
  simp_rw [←Finset.prod_pow]
  exact common_product_moment s hn (fun i x => F i x^2) _ (fun i _ => hi i) (fun i _ => hb i) hp

include hν hg he hc hh hd hf hr
theorem site_product_square :
    (∫ x,(∏ i ∈ s,F i x)^2 ∂μ h)≤((siteMomentCost ν D r)^s.card)^2 :=
  subset_square_bound hν hg he c hc hh hd loc F s hr
    (fun i => (hf i).growth) (fun i => (hf i).value)

theorem site_subset_moment : |labelMoment (μ h) F s|≤(siteMomentCost ν D r)^s.card := by
  letI := static_probability hν hg he c hc hh
  have ht := label_product_growth (fun i => (hf i).growth) s
  have t := mean_square_bound (static_integrable hν hg he c hc hh ht)
    (static_integrable hν hg he c hc hh (ht.pow 2))
  have b := t.trans (site_product_square hν hg he c hc hh hd loc F hf s hr)
  have u := pow_nonneg (site_cost_nonneg ν hd r) s.card
  unfold labelMoment
  exact (sq_le_sq.mp b).trans_eq (abs_of_nonneg u)


end
end SlabHeat3D.Bonded
