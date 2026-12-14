import SlabHeat3D.GradientWindow
import SlabHeat3D.Bonded.Base
import SlabHeat3D.Bonded.BareHeatKernel
import SlabHeat3D.Bonded.Energy
import SlabHeat3D.Bonded.GibbsPositions
import SlabHeat3D.Bonded.GibbsSource
import SlabHeat3D.Bonded.GibbsTemperate
import SlabHeat3D.Bonded.GradientBarrier
import SlabHeat3D.Bonded.GradientComparison
import SlabHeat3D.Bonded.GradientCurve
import SlabHeat3D.Bonded.GradientDrift
import SlabHeat3D.Bonded.GradientExistence
import SlabHeat3D.Bonded.GradientInput
import SlabHeat3D.Bonded.GradientPair
import SlabHeat3D.Bonded.GradientPath
import SlabHeat3D.Bonded.GradientStationary
import SlabHeat3D.Bonded.GradientTimeCost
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
local notation "K" => hartreeMatrix ν g 0 (0 : Conf)
local notation "W" => Set.Icc (0:ℝ)

open scoped ContDiff NNReal
variable {T : ℝ≥0}
local notation "J" => Set.Icc (0:ℝ) (T:ℝ)
local notation "R" => ThermalRecord n M T
variable (c : Field n M) (hc : ∀ i,0≤c i) {h : ℝ} (hh : h ∈ W 1)

local notation "ρ" => staticLaw ν g ε c h
local notation "E" => gradientEndpoint ν g ε c h
local notation "TG" => Function.HasTemperateGrowth
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

include hν hg he hc hh
theorem stationary_gradient_pair (w : Ω → R) {s : ℝ} (hs : s ∈ J)
    (hy : MeasurePreserving (fun z : Ph × Ω => E (w z.2) s z.1) ((ρ).prod P) ρ)
    {f l : Ph → ℝ} (hf : TG f) (hl : TG l) :
    |∫ z,gradientPair ν g ε c h f l s z.1 (w z.2) ∂((ρ).prod P)|≤gradientCost ν g s
      (positionSize ρ f) (momentumSize ρ f) (positionSize ρ l) (momentumSize ρ l) := by
  obtain ⟨a,d⟩ := stationary_gradient_cost hν hg he c hc hh measurePreserving_fst hy hf hl hs.1
  rw [←Real.norm_eq_abs]
  apply le_trans _ d
  apply norm_integral_le_of_norm_le a
  exact ae_of_all _ fun z => (Real.norm_eq_abs _).le.trans
    (gradient_pair_bound hν hg he c hc hh hf l (w z.2) z.1 hs)

/-- Integrate the absolute estimate before passing to long times.
The kernel integral is the bare inverse, with unit momentum weight. -/
theorem stationary_gradient_window (w : Ω → R)
    (hy : ∀ s ∈ J,MeasurePreserving (fun z : Ph × Ω => E (w z.2) s z.1) ((ρ).prod P) ρ)
    {f l : Ph → ℝ} (hf : TG f) (hl : TG l) :
    |∫ s in Set.Ioc (0:ℝ) T,∫ z,gradientPair ν g ε c h f l s z.1 (w z.2) ∂((ρ).prod P)|≤
      ∑ i,∑ j,(K⁻¹ i j*positionSize ρ f i*positionSize ρ l j+
        (if i=j then (1:ℝ) else 0)*momentumSize ρ f i*momentumSize ρ l j) := by
  obtain ⟨a,d⟩ := gradient_cost_integral hν hg
    (positionSize ρ f) (momentumSize ρ f) (positionSize ρ l) (momentumSize ρ l)
  have sub : Set.Ioc (0:ℝ) T ⊆ Set.Ioi 0 := fun _ ht => ht.1
  rw [←d,←Real.norm_eq_abs]
  refine le_trans (norm_integral_le_of_norm_le (a.mono_set sub) ?_)
    (setIntegral_mono_set a ?_ (ae_of_all _ fun _ ht => sub ht))
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_eq_abs]
    have t : s ∈ J := ⟨hs.1.le,hs.2⟩
    exact stationary_gradient_pair hν hg he c hc hh P w t (hy s t) hf hl
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact gradient_cost_nonneg hν hg _ _ _ _ (fun _ => Real.sqrt_nonneg _)
      (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _)
      (fun _ => Real.sqrt_nonneg _) (le_of_lt hs)

end
end SlabHeat3D.Bonded
