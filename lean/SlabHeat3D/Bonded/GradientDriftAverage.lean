import SlabHeat3D.GradientDriftAverage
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
import SlabHeat3D.Bonded.GradientDriftLimit
import SlabHeat3D.Bonded.GradientEnvelope
import SlabHeat3D.Bonded.GradientEvolution
import SlabHeat3D.Bonded.GradientExistence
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
local notation "W" => Set.Icc (0:ℝ)

open ProbabilityTheory
open scoped NNReal ENNReal ContDiff
local notation "Ω" => GradientNoise n M
local notation "P" => gradientNoiseLaw n M
local notation "TG" => Function.HasTemperateGrowth
variable (c : Field n M) (hc : ∀ i,0≤c i) {h : ℝ} (hh : h ∈ W 1)
local notation "ρ" => staticLaw ν g ε c h
local notation "Y" => gradientState ν g ε c h
local notation "Z" => Measure.prod ρ P
local notation "A" => gradientTransition ν g ε c h
local notation "V" => gradientTranslation
local notation "S" => Measure.prod Z P
local notation "Sample" => (Ph × Ω) × Ω

def translatedCorrelation (ν g ε : ℝ) (c : Conf) (h : ℝ) (f l : Ph → ℝ)
    (t : ℝ≥0) (s : ℝ) :=
  ∫ z,f (gradientState ν g ε c h t (V z.1.1 z.1.2 s) z.2)*l z.1.1
    ∂(((staticLaw ν g ε c h).prod P).prod P)

def diffusionDriftTerm (ν g ε : ℝ) (c : Conf) (h : ℝ) (f l : Ph → ℝ) (t : ℝ≥0) :=
  ∫ z,fderiv ℝ (fun y => f (gradientState ν g ε c h t y z.2)) z.1.1
    (gradientDrift ν g ε c h z.1.1)*l z.1.1 ∂(((staticLaw ν g ε c h).prod P).prod P)

include hν hg he hc hh
set_option maxHeartbeats 650000 in
/-- The drift part of the short transition gives exactly the first-order
term of the paper's generator, including the initial weight. -/
theorem diffusion_drift_average {f l : Ph → ℝ} (hf : TG f) (hl : TG l) (t : ℝ≥0) :
    Tendsto (fun s : ℝ =>
      (A f l t s.toNNReal-translatedCorrelation ν g ε c h f l t s)/s)
      (𝓝[>] 0) (𝓝 (diffusionDriftTerm ν g ε c h f l t)) := by
  letI := static_probability hν hg he c hc hh
  let U := fun (s : ℝ) (z : Sample) => f (Y t (Y s.toNNReal z.1.1 z.1.2) z.2)*l z.1.1
  let H := fun (s : ℝ) (z : Sample) => f (Y t (V z.1.1 z.1.2 s) z.2)*l z.1.1
  let F := fun (s : ℝ) (z : Sample) => (U s z-H s z)/s
  have m := hf.1.continuous.measurable.comp (measurable_gradient_state (ν:=ν) hg he c hc hh t)
  have ml : Measurable (fun z : Sample => l z.1.1) :=
    hl.1.continuous.measurable.comp (measurable_fst.comp measurable_fst)
  have mu (s : ℝ) : Measurable (U s) := (m.comp
    (((measurable_gradient_state hg he c hc hh s.toNNReal).comp measurable_fst).prodMk
      measurable_snd)).mul ml
  have mh (s : ℝ) : Measurable (H s) := (m.comp
    (((measurable_gradient_translation s).comp measurable_fst).prodMk measurable_snd)).mul ml
  obtain ⟨R,B,r,k,d⟩ := gradient_short_displacement hν hg he c hc hh
  obtain ⟨G,a,e⟩ := gradient_future_test_bound hν hg he c hc hh t hf r
  have p : MeasurePreserving Prod.fst S Z := measurePreserving_fst
  obtain ⟨L,j,q⟩ := moment_test_bound (moment_pull (static_norm_moments hν hg he c hc hh)
    ((measurePreserving_fst (μ:=ρ) (ν:=P)).comp p)) hl
  have lz (z : Sample) : |l z.1.1|≤L z := (q z _ le_rfl).1
  have lim : Tendsto (fun s => ∫ z,F s z ∂S) (𝓝[>] 0)
      (𝓝 (diffusionDriftTerm ν g ε c h f l t)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun z => G z*B z*L z)
      (Eventually.of_forall fun s => (((mu s).sub (mh s)).div_const s).aestronglyMeasurable) _
      (moment_integrable (moment_mul (moment_mul a k) j))
    · refine ae_of_all _ fun z => ?_
      have v := gradient_drift_limit (ν:=ν) hg he c hc hh z.1.1 z.1.2
        (hf.1.comp (smooth_gradient_state (ν:=ν) hg he c hc hh t z.2))
      apply (v.mul_const (l z.1.1)).congr
      intro s
      simp only [U,H,Function.comp_apply]
      ring
    · filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with s hs
      refine ae_of_all _ fun z => ?_
      obtain ⟨u,v,w⟩ := d z s ⟨hs.1.le,hs.2⟩
      have m1 := (e z _ _ u v).2.trans (mul_le_mul_of_nonneg_left w (a.pos z))
      dsimp only [F,U,H]
      rw [←sub_mul,Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos hs.1,div_le_iff₀ hs.1]
      exact (mul_le_mul m1 (lz z) (abs_nonneg _) (mul_nonneg (a.pos z)
        (mul_nonneg (k.pos z) hs.1.le))).trans_eq (by ring)
  apply lim.congr'
  filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with s hs
  have i := moment_integrable (moment_mul a j)
  have iu : Integrable (U s) S := i.mono' (mu s).aestronglyMeasurable (ae_of_all _ fun z => by
    obtain ⟨u,v,_⟩ := d z s ⟨hs.1.le,hs.2⟩
    rw [Real.norm_eq_abs]
    unfold U
    rw [abs_mul]
    exact mul_le_mul (e z _ _ u v).1 (lz z) (abs_nonneg _) (a.pos z))
  have ih : Integrable (H s) S := i.mono' (mh s).aestronglyMeasurable (ae_of_all _ fun z => by
    obtain ⟨u,v,_⟩ := d z s ⟨hs.1.le,hs.2⟩
    rw [Real.norm_eq_abs]
    unfold H
    rw [abs_mul]
    exact mul_le_mul (e z _ _ v u).1 (lz z) (abs_nonneg _) (a.pos z))
  unfold F
  rw [integral_div,integral_sub iu ih]
  rfl

end
end SlabHeat3D.Bonded
