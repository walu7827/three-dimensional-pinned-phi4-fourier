import SlabHeat3D.HeatTransportBounds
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
local notation "Y" => gradientState ν g ε c h
local notation "V" => GradientVector n M
local notation "γ" => gradientNormals n M
local notation "v" => gradientVectorPhase
local notation "J" => Set.Ioo (-1:ℝ) 1
local notation "T3" => (Ph × V) × Ω
local notation "Q" => Measure.prod (Measure.prod ρ γ) P
local notation "R" => heatScore ν g ε c h
local notation "U" => heatValue ν g ε c h
local notation "L" => heatSlope ν g ε c h

include hν hg he hc hh

theorem heat_sample_moments :
    MomentBound Q (fun z => ‖z.1.1‖) ∧ MomentBound Q (fun z => ‖v z.1.2‖) := by
  letI := static_probability hν hg he c hc hh
  letI : IsProbabilityMeasure γ := gradient_normals_probability
  letI : SFinite γ := inferInstanceAs (SFinite (Measure.pi fun _ : Bool × I => gaussianReal 0 1))
  have a : MeasurePreserving Prod.fst Q (Measure.prod ρ γ) := measurePreserving_fst
  exact ⟨moment_pull (static_norm_moments hν hg he c hc hh)
    ((measurePreserving_fst (μ:=ρ) (ν:=γ)).comp a),
    moment_pull (u:=fun z : T3 => z.1.2) (phase_normal_moments (n:=n) (M:=M)) ((measurePreserving_snd (μ:=ρ) (ν:=γ)).comp a)⟩

theorem heat_initial_bounds {l : Ph → ℝ} (hl : TG l) :
    HeatBound Q (fun _ z => l z.1.1) ∧
    HeatBound Q (fun _ z => fderiv ℝ l z.1.1 (v z.1.2)) := by
  letI := static_probability hν hg he c hc hh
  letI : IsProbabilityMeasure γ := gradient_normals_probability
  obtain ⟨x,y⟩ := heat_sample_moments hν hg he c hc hh
  obtain ⟨B,a,e⟩ := moment_test_bound x hl
  have m : Measurable (fun z : T3 => fderiv ℝ l z.1.1 (v z.1.2)) := by
    simp_rw [phase_normal_expand]
    exact Finset.measurable_sum _ fun i _ =>
      ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)).mul
        ((phase_direction_temperate hl (phaseUnit i)).1.continuous.measurable.comp
          (measurable_fst.comp measurable_fst))
  refine ⟨⟨fun _ => hl.1.continuous.measurable.comp (measurable_fst.comp measurable_fst),
    B,a,fun _ _ z => (e z _ le_rfl).1⟩,fun _ => m,_,moment_mul a y,fun _ _ z => ?_⟩
  rw [←Real.norm_eq_abs]
  exact ((fderiv ℝ l z.1.1).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (e z _ le_rfl).2 (norm_nonneg _))

theorem heat_score_bound {l : Ph → ℝ} (hl : TG l) :
    HeatBound Q (fun _ z => R l z.1.1 (v z.1.2)) := by
  obtain ⟨a,d⟩ := heat_initial_bounds hν hg he c hc hh hl
  exact heat_bound_sub d (heat_bound_mul a
    (heat_initial_bounds hν hg he c hc hh (static_energy_growth ν g ε c h)).2)

theorem heat_transport_bounds {f : Ph → ℝ} (hf : TG f) (t : ℝ≥0) :
    HeatBound Q (U f t) ∧ HeatBound Q (L f t) := by
  letI := static_probability hν hg he c hc hh
  letI : IsProbabilityMeasure γ := gradient_normals_probability
  obtain ⟨x,y⟩ := heat_sample_moments hν hg he c hc hh
  obtain ⟨G,a,d⟩ := gradient_window_moments (ν:=ν) hg he c hc hh (moment_add x y)
    (w:=Prod.snd) measurePreserving_snd t
  obtain ⟨B,k,e⟩ := moment_test_bound a hf
  have p : 0≤gradientMixRate ν t := by unfold gradientMixRate; positivity
  have g1 (r : ℝ) (hr : r ∈ J) (z : T3) : ‖Y t (heatPoint r z) z.2‖≤G z := by
    apply d z _ _ t ⟨t.coe_nonneg,le_rfl⟩
    apply (norm_add_le ..).trans
    apply add_le_add le_rfl
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr ⟨hr.1.le,hr.2.le⟩)
  refine ⟨⟨measurable_heat_value hg he c hc hh hf t,B,k,fun r hr z =>
    (e z _ (g1 r hr z)).1⟩,measurable_heat_slope hg he c hc hh hf t,_,
    moment_mul k (moment_mul (moment_constant p) y),fun r hr z => ?_⟩
  exact (heat_transport_norm hν hg he c hc hh hf t z.2 (heatPoint r z) _).trans
    (mul_le_mul_of_nonneg_right (e z _ (g1 r hr z)).2 (mul_nonneg p (norm_nonneg _)))

end
end SlabHeat3D.Bonded
