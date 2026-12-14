import SlabHeat3D.GradientShortBounds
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
local notation "E" => gradientEndpoint ν g ε c h
local notation "Y" => gradientState ν g ε c h
local notation "Z" => Measure.prod ρ P
local notation "N" => gradientNoiseRecord (n:=n) (M:=M)
local notation "C" => diffusionCorrelation ν g ε c h
local notation "V" => gradientTranslation
local notation "S" => Measure.prod Z P
local notation "Sample" => (Ph × Ω) × Ω

include hν hg he hc hh
/-- Moment control of the short displacement after subtracting the
Brownian translation, simultaneously for the two starting points. -/
theorem gradient_short_displacement :
    ∃ R B,MomentBound S R ∧ MomentBound S B ∧ ∀ (z : Sample) s,s ∈ W 1 →
      ‖Y s.toNNReal z.1.1 z.1.2‖≤R z ∧ ‖V z.1.1 z.1.2 s‖≤R z ∧
      ‖Y s.toNNReal z.1.1 z.1.2-V z.1.1 z.1.2 s‖≤B z*s := by
  letI := static_probability hν hg he c hc hh
  have p : MeasurePreserving Prod.fst S Z := measurePreserving_fst
  have x := moment_pull (static_norm_moments hν hg he c hc hh)
    ((measurePreserving_fst (μ:=ρ) (ν:=P)).comp p)
  have w := moment_pull (gradient_noise_moments (n:=n) (M:=M) 1 (by norm_num))
    ((measurePreserving_snd (μ:=ρ) (ν:=P)).comp p)
  obtain ⟨G,a,d⟩ := gradient_prepared_moments hν hg he c hc hh 1
  obtain ⟨B,k,e⟩ := moment_drift_bound (ν:=ν) (g:=g) (ε:=ε) (h:=h) c a
  refine ⟨_,_,moment_add (moment_pull a p) (moment_add x w),moment_pull k p,?_⟩
  intro z s hs
  have st : s ∈ W ((1:ℝ≥0):ℝ) := by simpa using hs
  rw [←gradient_horizon_real hg he c hc hh _ _ st]
  refine ⟨(d _ _ st).trans (le_add_of_nonneg_right (add_nonneg (x.pos z) (w.pos z))),
    (norm_add_le ..).trans ((add_le_add le_rfl (gradient_drive_bound _ st)).trans
      (le_add_of_nonneg_left (a.pos _))),?_⟩
  let X := fun r => E (N 1 z.1.2) r z.1.1
  have eq : X s-V z.1.1 z.1.2 s=∫ r in (0:ℝ)..s,b (X r) := by
    have q : X s=z.1.1+(∫ r in (0:ℝ)..s,b (X r))+
        (gradientDrive z.1.2 s-gradientDrive z.1.2 0) :=
      (gradient_record_drive hg he c hc hh z.1.1 z.1.2 1).2 s st
    rw [q]
    unfold gradientTranslation
    abel
  change ‖X s-_‖≤_
  rw [eq]
  have bd := intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) («b»:=s)
    (f:=fun r => b (X r)) («C»:=B z.1) (fun r hr => by
      rw [uIoc_of_le hs.1] at hr
      exact e _ _ (d _ r ⟨hr.1.le,hr.2.trans st.2⟩))
  simpa only [sub_zero,abs_of_nonneg hs.1] using bd

theorem gradient_future_test_bound (t : ℝ≥0) {f : Ph → ℝ} (hf : TG f)
    {R : ((Phase n M × GradientNoise n M) × GradientNoise n M) → ℝ}
    (r : MomentBound S R) :
    ∃ B,MomentBound S B ∧ ∀ (z : Sample) x y,‖x‖≤R z → ‖y‖≤R z →
      |f (Y t x z.2)|≤B z ∧
      |f (Y t x z.2)-f (Y t y z.2)|≤B z*‖x-y‖ := by
  letI := static_probability hν hg he c hc hh
  obtain ⟨G,a,d⟩ := gradient_window_moments (ν:=ν) hg he c hc hh r
    (measurePreserving_snd (μ:=Z) (ν:=P)) t
  obtain ⟨B,k,e⟩ := moment_test_bound a hf
  have p : 0≤gradientMixRate ν t := by unfold gradientMixRate; positivity
  refine ⟨_,moment_add k (moment_mul k (moment_constant p)),?_⟩
  intro z x y hx hy
  have st : (t:ℝ) ∈ W t := ⟨t.coe_nonneg,le_rfl⟩
  have u : ‖Y t x z.2‖≤G z := d z x hx t st
  have v : ‖Y t y z.2‖≤G z := d z y hy t st
  refine ⟨(e z _ u).1.trans (le_add_of_nonneg_right (mul_nonneg (k.pos z) p)),?_⟩
  have m : |f (Y t x z.2)-f (Y t y z.2)|≤B z*‖Y t x z.2-Y t y z.2‖ := by
    apply (convex_closedBall (0 : Ph) (G z)).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => hf.1.differentiable (by simp) y) _
      (by simpa [Metric.mem_closedBall] using v) (by simpa [Metric.mem_closedBall] using u)
    intro y hy
    exact (e z y (by simpa [Metric.mem_closedBall] using hy)).2
  apply m.trans
  apply (mul_le_mul_of_nonneg_left
    (gradient_endpoint_contraction hν hg he c hc hh (N t z.2) x y st) (k.pos z)).trans
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (k.pos z)) (norm_nonneg _)

end
end SlabHeat3D.Bonded
