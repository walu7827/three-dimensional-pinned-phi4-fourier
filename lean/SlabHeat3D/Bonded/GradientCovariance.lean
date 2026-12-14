import SlabHeat3D.GradientCovariance
import SlabHeat3D.Bonded.Base
import SlabHeat3D.Bonded.BareHeatKernel
import SlabHeat3D.Bonded.Energy
import SlabHeat3D.Bonded.GibbsPositions
import SlabHeat3D.Bonded.GibbsSource
import SlabHeat3D.Bonded.GibbsTemperate
import SlabHeat3D.Bonded.GradientBarrier
import SlabHeat3D.Bonded.GradientComparison
import SlabHeat3D.Bonded.GradientCoupling
import SlabHeat3D.Bonded.GradientCurve
import SlabHeat3D.Bonded.GradientDrift
import SlabHeat3D.Bonded.GradientExistence
import SlabHeat3D.Bonded.GradientInput
import SlabHeat3D.Bonded.GradientMixCost
import SlabHeat3D.Bonded.GradientMixing
import SlabHeat3D.Bonded.GradientPair
import SlabHeat3D.Bonded.GradientPath
import SlabHeat3D.Bonded.GradientStationary
import SlabHeat3D.Bonded.GradientTimeCost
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
local notation "Ph" => Phase n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "W" => Set.Icc (0:ℝ)

open scoped ContDiff NNReal
variable {T : ℝ≥0}
variable (c : Field n M) (hc : ∀ i,0≤c i) {h : ℝ} (hh : h ∈ W 1)

local notation "ρ" => staticLaw ν g ε c h
local notation "E" => gradientEndpoint ν g ε c h
local notation "TG" => Function.HasTemperateGrowth
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
variable (w : ∀ L : ℝ≥0,Ω → ThermalRecord n M L)
include hν hg he hc hh
/-- First let auxiliary time tend to infinity on one fixed slab.
Only stationarity and independent sampling of the drive are needed here. -/
theorem gradient_correlation_limit
    (stationary : ∀ (L : ℝ≥0) (s : ℝ),s ∈ W L →
      MeasurePreserving (fun z : Ph × Ω => E (w L z.2) s z.1) ((ρ).prod P) ρ)
    {f l : Ph → ℝ} (hf : TG f) (hl : TG l) :
    Tendsto (fun N : ℕ => ∫ z,f (E (w N z.2) N z.1)*l z.1 ∂((ρ).prod P)) atTop
      (𝓝 ((∫ x,f x ∂ρ)*(∫ x,l x ∂ρ))) := by
  obtain ⟨C,d⟩ := gradient_correlation_decay hν hg he c hc hh P hf hl
  have a := ((gradient_mix_rate_zero hν).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).mul_const C
  rw [zero_mul] at a
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) a
  have ht : (N:ℝ) ∈ W ((N:ℝ≥0):ℝ) := ⟨by positivity,by simp⟩
  rw [Real.norm_eq_abs]
  exact d N (w N) N ht (stationary N N ht)

/-- R7 §2, proof of (58). The two outstanding identities concern the
auxiliary noise law at finite times: stationarity and the integrated
derivative of the correlation. No infinite-time or spatial estimate
is an input. -/
theorem gradient_covariance_of_finite_identity
    (stationary : ∀ (L : ℝ≥0) (s : ℝ),s ∈ W L →
      MeasurePreserving (fun z : Ph × Ω => E (w L z.2) s z.1) ((ρ).prod P) ρ)
    (identity : ∀ (L : ℝ≥0) (f l : Ph → ℝ),TG f → TG l →
      (∫ x,f x*l x ∂ρ)-(∫ z,f (E (w L z.2) L z.1)*l z.1 ∂((ρ).prod P))=
        ∫ s in Set.Ioc (0:ℝ) L,∫ z,gradientPair ν g ε c h f l s z.1 (w L z.2) ∂((ρ).prod P)) :
    GradientCovarianceBound ν g ρ := by
  intro f l hf hl
  have a := gradient_correlation_limit hν hg he c hc hh P w stationary hf hl
  apply le_of_tendsto' ((a.const_sub (∫ x,f x*l x ∂ρ)).abs)
  intro N
  have e := identity N f l hf hl
  simp only [NNReal.coe_natCast] at e
  rw [e]
  exact stationary_gradient_window hν hg he c hc hh P (w N) (stationary N) hf hl

end
end SlabHeat3D.Bonded
