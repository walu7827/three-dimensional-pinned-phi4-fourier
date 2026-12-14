import SlabHeat3D.GradientDerivative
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
import SlabHeat3D.Bonded.GradientDrift
import SlabHeat3D.Bonded.GradientEnvelope
import SlabHeat3D.Bonded.GradientEvolution
import SlabHeat3D.Bonded.GradientExistence
import SlabHeat3D.Bonded.GradientInput
import SlabHeat3D.Bonded.GradientMixCost
import SlabHeat3D.Bonded.GradientMixing
import SlabHeat3D.Bonded.GradientPair
import SlabHeat3D.Bonded.GradientPairContinuity
import SlabHeat3D.Bonded.GradientPath
import SlabHeat3D.Bonded.GradientPathMoments
import SlabHeat3D.Bonded.GradientRestart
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
local notation "P" => gradientNoiseLaw n M
local notation "TG" => Function.HasTemperateGrowth
variable (c : Field n M) (hc : ∀ i,0≤c i) {h : ℝ} (hh : h ∈ W 1)
local notation "ρ" => staticLaw ν g ε c h
local notation "E" => gradientEndpoint ν g ε c h
local notation "Z" => Measure.prod ρ P
local notation "N" => gradientNoiseRecord (n:=n) (M:=M)
local notation "C" => diffusionCorrelation ν g ε c h
local notation "D" => diffusionRate ν g ε c h
local notation "A" => gradientTransition ν g ε c h

/-- Remaining weak generator limit in the proof of R7 (58). Both copies
of the noise and the initial law are specified. The initial test stays fixed. -/
def GradientShortLimit (ν g ε : ℝ) (c : Conf) (h : ℝ) : Prop :=
  ∀ (f l : Ph → ℝ),TG f → TG l → ∀ t : ℝ≥0,0<t →
    Tendsto (fun u : ℝ =>
      (gradientTransition ν g ε c h f l t u.toNNReal-gradientTransition ν g ε c h f l t 0)/u)
      (𝓝[>] 0) (𝓝 (-diffusionRate ν g ε c h t f l t))

include hg he hc hh
theorem diffusion_rate_horizon (T : ℝ≥0) (f l : Ph → ℝ) {s : ℝ} (hs : s ∈ W T) :
    D T f l s=D s.toNNReal f l s.toNNReal := by
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  have eq : E (N T z.2) s=E (N s.toNNReal z.2) s.toNNReal := by
    funext x
    exact gradient_horizon_real hg he c hc hh x z.2 hs
  simp only [gradientPair,eq]

include hν
theorem diffusion_shift (T : ℝ≥0) {f l : Ph → ℝ} (hf : TG f) (hl : TG l)
    {s : ℝ} (hs : s ∈ W T) (u t : ℝ≥0) (e : u+t=s.toNNReal) :
    A f l t u=C T f l s := by
  rw [gradient_transition_eq hν hg he c hc hh hf hl,e]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by dsimp only; rw [gradient_horizon_real hg he c hc hh _ _ hs]

theorem diffusion_right_deriv (short : GradientShortLimit ν g ε c h)
    (T : ℝ≥0) {f l : Ph → ℝ} (hf : TG f) (hl : TG l)
    (s : ℝ) (hs : s ∈ Set.Ioo (0:ℝ) T) :
    HasDerivWithinAt (C T f l) (-(D T f l s)) (Set.Ioi s) s := by
  have st : s ∈ W T := ⟨hs.1.le,hs.2.le⟩
  rw [diffusion_rate_horizon hg he c hc hh T f l st]
  have shift : Tendsto (fun r : ℝ => r-s) (𝓝[>] s) (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using ((continuous_id.sub (continuous_const (y:=s))).continuousAt
        (x:=s)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi s))
    · filter_upwards [self_mem_nhdsWithin] with r hr using sub_pos.mpr (show s<r from hr)
  apply (hasDerivWithinAt_iff_tendsto_slope' (show s ∉ Set.Ioi s by simp)).mpr
  apply ((short f l hf hl s.toNNReal (Real.toNNReal_pos.mpr hs.1)).comp shift).congr'
  filter_upwards [Ioc_mem_nhdsGT hs.2] with r hr
  have rt : r ∈ W T := ⟨(hs.1.trans hr.1).le,hr.2⟩
  have eq : (r-s).toNNReal+s.toNNReal=r.toNNReal := by
    apply NNReal.eq
    rw [NNReal.coe_add,Real.coe_toNNReal _ (sub_nonneg.mpr hr.1.le),
      Real.coe_toNNReal _ st.1,Real.coe_toNNReal _ rt.1,sub_add_cancel]
  rw [Function.comp_apply,slope_def_field,diffusion_shift hν hg he c hc hh T hf hl rt _ _ eq,
    diffusion_shift hν hg he c hc hh T hf hl st _ _ (zero_add _)]

theorem diffusion_finite_identity (short : GradientShortLimit ν g ε c h)
    (T : ℝ≥0) {f l : Ph → ℝ} (hf : TG f) (hl : TG l) :
    (∫ x,f x*l x ∂ρ)-C T f l T=∫ s in Set.Ioc (0:ℝ) T,D T f l s := by
  have z : C T f l 0=∫ x,f x*l x ∂ρ := by
    have p : MeasurePreserving Prod.fst Z ρ := measurePreserving_fst
    refine Eq.trans ?_ (p.hasLaw.integral_comp
      (f:=fun x => f x*l x) (hf.mul hl).1.continuous.measurable.aestronglyMeasurable)
    apply integral_congr_ae
    refine ae_of_all _ fun y => ?_
    dsimp only
    rw [gradient_horizon_real hg he c hc hh _ _ (show (0:ℝ) ∈ W T from ⟨le_rfl,T.coe_nonneg⟩),
      Real.toNNReal_zero,gradient_state_zero hg he c hc hh]
    rfl
  obtain ⟨a,d⟩ := diffusion_continuous hν hg he c hc hh T hf hl
  have e := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le T.coe_nonneg a
    (diffusion_right_deriv hν hg he c hc hh short T hf hl)
    (ContinuousOn.intervalIntegrable_of_Icc T.coe_nonneg d.neg)
  rw [intervalIntegral.integral_neg,intervalIntegral.integral_of_le T.coe_nonneg,z] at e
  linarith

end
end SlabHeat3D.Bonded
