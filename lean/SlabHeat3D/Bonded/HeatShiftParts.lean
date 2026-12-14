import SlabHeat3D.HeatShiftParts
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
import SlabHeat3D.Bonded.HeatTransport
import SlabHeat3D.Bonded.HeatTransportBounds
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
local notation "Ω" => GradientNoise n M
local notation "P" => gradientNoiseLaw n M
local notation "TG" => Function.HasTemperateGrowth
variable (c : Field n M) (hc : ∀ i,0≤c i) {h : ℝ} (hh : h ∈ W 1)
local notation "ρ" => staticLaw ν g ε c h
local notation "γ" => gradientNormals n M
local notation "v" => gradientVectorPhase
local notation "J" => Set.Ioo (-1:ℝ) 1
local notation "Q" => Measure.prod (Measure.prod ρ γ) P
local notation "R" => heatScore ν g ε c h
local notation "F" => heatTransport ν g ε c h
local notation "U" => heatValue ν g ε c h
local notation "L" => heatSlope ν g ε c h

include hg he hc hh

theorem heat_shift_parts_aux {f : Ph → ℝ} (hf : TG f) (t : ℝ≥0)
    (w : Ω) (a : Ph) (r : ℝ) (x : Ph) :
    fderiv ℝ (fun y => F f t w (y+r • a)) x a=fderiv ℝ (F f t w) (x+r • a) a := by
  have d := (smooth_heat_transport (ν:=ν) hg he c hc hh hf t w).differentiable (by simp)
  have e := (d (x+r • a)).hasFDerivAt.comp x ((hasFDerivAt_id x).add_const (r • a))
  exact DFunLike.congr_fun e.fderiv a

include hν
/-- Move just one derivative to the density at the original point.
No second derivative bound on the transported test is required. -/
theorem heat_shift_parts {f l : Ph → ℝ} (hf : TG f) (hl : TG l)
    (t : ℝ≥0) {r : ℝ} (hr : r ∈ J) :
    (∫ z,L f t r z*l z.1.1 ∂Q)=-(∫ z,U f t r z*R l z.1.1 (v z.1.2) ∂Q) := by
  letI := static_probability hν hg he c hc hh
  letI : IsProbabilityMeasure γ := gradient_normals_probability
  letI : SFinite γ := inferInstanceAs (SFinite (Measure.pi fun _ : Bool × I => gaussianReal 0 1))
  obtain ⟨u,d⟩ := heat_transport_bounds hν hg he c hc hh hf t
  have a := (heat_initial_bounds hν hg he c hc hh hl).1
  have k := heat_score_bound hν hg he c hc hh hl
  refine heat_section_parts (heat_bound_integrable (heat_bound_mul u a) hr)
    (heat_bound_integrable (heat_bound_mul d a) hr)
    (heat_bound_integrable (heat_bound_mul u k) hr) ?_
  intro y w i j m
  let B := fun x => F f t w (x+r • v y)
  have db : Differentiable ℝ B :=
    ((smooth_heat_transport hg he c hc hh hf t w).differentiable (by simp)).comp
      (differentiable_id.add_const _)
  have e (x : Ph) : L f t r ((x,y),w)=fderiv ℝ B x (v y) :=
    (heat_shift_parts_aux hg he c hc hh hf t w (v y) r x).symm
  change Integrable (fun x => L f t r ((x,y),w)*l x) ρ at j
  change (∫ x,L f t r ((x,y),w)*l x ∂ρ)=_
  simp_rw [e] at j ⊢
  exact heat_static_parts hν hg he c hc hh (v y) hl db i j m

theorem heat_correlation_derivative {f l : Ph → ℝ} (hf : TG f) (hl : TG l)
    (t : ℝ≥0) {r : ℝ} (hr : r ∈ J) :
    HasDerivAt (fun s => ∫ z,U f t s z*l z.1.1 ∂Q)
      (-(∫ z,U f t r z*R l z.1.1 (v z.1.2) ∂Q)) r := by
  rw [←heat_shift_parts hν hg he c hc hh hf hl t hr]
  obtain ⟨u,d⟩ := heat_transport_bounds hν hg he c hc hh hf t
  have a := (heat_initial_bounds hν hg he c hc hh hl).1
  exact heat_integral_derivative (heat_bound_mul u a) (heat_bound_mul d a)
    (fun z s => (heat_value_deriv hg he c hc hh hf t z s).mul_const _) hr

end
end SlabHeat3D.Bonded
