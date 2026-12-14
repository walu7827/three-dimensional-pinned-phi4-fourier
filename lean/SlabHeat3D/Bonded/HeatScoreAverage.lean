import SlabHeat3D.HeatScoreAverage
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
local notation "b" => gradientDrift ν g ε c h
local notation "N" => gradientNoiseRecord (n:=n) (M:=M)
local notation "γ" => gradientNormals n M
local notation "v" => gradientVectorPhase
local notation "H" => staticEnergy ν g ε c h
local notation "J" => Set.Ioo (-1:ℝ) 1
local notation "Q" => Measure.prod (Measure.prod ρ γ) P
local notation "R" => heatScore ν g ε c h
local notation "F" => heatTransport ν g ε c h
local notation "U" => heatValue ν g ε c h
local notation "L" => heatSlope ν g ε c h

include hν hg he hc hh

theorem heat_centered_score {f l : Ph → ℝ} (hf : TG f) (hl : TG l) (t : ℝ≥0) :
    (∫ z,U f t 0 z*R l z.1.1 (v z.1.2) ∂Q)=0 := by
  letI := static_probability hν hg he c hc hh
  letI : IsProbabilityMeasure γ := gradient_normals_probability
  letI : SFinite γ := inferInstanceAs (SFinite (Measure.pi fun _ : Bool × I => gaussianReal 0 1))
  have i := heat_bound_integrable (heat_bound_mul
    (heat_transport_bounds hν hg he c hc hh hf t).1
    (heat_score_bound hν hg he c hc hh hl)) (show (0:ℝ) ∈ J by norm_num)
  have a := heat_integrate_middle (g:=fun _ => 0) i (fun x w => by
    simp only [heatValue,heatPoint,zero_smul,add_zero]
    rw [integral_const_mul,phase_normal_linear,mul_zero])
  exact a.2.trans (by simp)

theorem heat_pair_average {f l : Ph → ℝ} (hf : TG f) (hl : TG l) (t : ℝ≥0) :
    Integrable (fun z => L f t 0 z*fderiv ℝ l z.1.1 (v z.1.2)) Q ∧
    (∫ z,L f t 0 z*fderiv ℝ l z.1.1 (v z.1.2) ∂Q)=diffusionRate ν g ε c h t f l t := by
  letI := static_probability hν hg he c hc hh
  letI : IsProbabilityMeasure γ := gradient_normals_probability
  letI : SFinite γ := inferInstanceAs (SFinite (Measure.pi fun _ : Bool × I => gaussianReal 0 1))
  have i := heat_bound_integrable (heat_bound_mul
    (heat_transport_bounds hν hg he c hc hh hf t).2
    (heat_initial_bounds hν hg he c hc hh hl).2) (show (0:ℝ) ∈ J by norm_num)
  refine ⟨i,(heat_integrate_middle
    (g:=fun z => gradientPair ν g ε c h f l t z.1 (N t z.2)) i ?_).2⟩
  intro x w
  simp only [heatSlope,heatPoint,zero_smul,add_zero]
  exact phase_pair_trace (F f t w) l x

theorem heat_drift_average {f l : Ph → ℝ} (hf : TG f) (hl : TG l) (t : ℝ≥0) :
    Integrable (fun z => L f t 0 z*(l z.1.1*fderiv ℝ H z.1.1 (v z.1.2))) Q ∧
    (∫ z,L f t 0 z*(l z.1.1*fderiv ℝ H z.1.1 (v z.1.2)) ∂Q)=
      -diffusionDriftTerm ν g ε c h f l t := by
  letI := static_probability hν hg he c hc hh
  letI : IsProbabilityMeasure γ := gradient_normals_probability
  letI : SFinite γ := inferInstanceAs (SFinite (Measure.pi fun _ : Bool × I => gaussianReal 0 1))
  have i := heat_bound_integrable (heat_bound_mul
    (heat_transport_bounds hν hg he c hc hh hf t).2
    (heat_bound_mul (heat_initial_bounds hν hg he c hc hh hl).1
      (heat_initial_bounds hν hg he c hc hh (static_energy_growth ν g ε c h)).2))
    (show (0:ℝ) ∈ J by norm_num)
  let B := fun z : Ph × Ω => -(fderiv ℝ (F f t z.2) z.1 (b z.1)*l z.1)
  have e := heat_integrate_middle (g:=B) i (fun x w => by
    simp only [heatSlope,heatPoint,zero_smul,add_zero]
    exact phase_drift_trace (ν:=ν) (g:=g) (ε:=ε) (h:=h) c (F f t w) l x)
  have p := heat_drop_middle (μ:=ρ) (σ:=P) (τ:=P)
  refine ⟨i,e.2.trans ((p.hasLaw.integral_comp e.1.aestronglyMeasurable).symm.trans ?_)⟩
  unfold diffusionDriftTerm
  rw [←integral_neg]
  rfl

theorem heat_score_average {f l : Ph → ℝ} (hf : TG f) (hl : TG l) (t : ℝ≥0) :
    -(∫ z,L f t 0 z*R l z.1.1 (v z.1.2) ∂Q)=
      -diffusionRate ν g ε c h t f l t-diffusionDriftTerm ν g ε c h f l t := by
  obtain ⟨i,e⟩ := heat_pair_average hν hg he c hc hh hf hl t
  obtain ⟨j,d⟩ := heat_drift_average hν hg he c hc hh hf hl t
  simp only [heatScore,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,mul_sub]
  rw [integral_sub i j,e,d]
  ring

end
end SlabHeat3D.Bonded
