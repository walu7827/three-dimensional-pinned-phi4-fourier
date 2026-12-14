import SlabHeat3D.GradientRestart
import SlabHeat3D.Bonded.Base
import SlabHeat3D.Bonded.BareHeatKernel
import SlabHeat3D.Bonded.Energy
import SlabHeat3D.Bonded.GibbsPositions
import SlabHeat3D.Bonded.GibbsSource
import SlabHeat3D.Bonded.GibbsTemperate
import SlabHeat3D.Bonded.GradientBarrier
import SlabHeat3D.Bonded.GradientComparison
import SlabHeat3D.Bonded.GradientCoupling
import SlabHeat3D.Bonded.GradientCovariance
import SlabHeat3D.Bonded.GradientCurve
import SlabHeat3D.Bonded.GradientDrift
import SlabHeat3D.Bonded.GradientEvolution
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
local notation "I" => Site n M
local notation "Ph" => Phase n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "W" => Set.Icc (0:ℝ)

open ProbabilityTheory
open scoped NNReal ENNReal ContDiff
local notation "Ω" => GradientNoise n M
local notation "P" => gradientNoiseLaw n M
variable (c : Field n M) (hc : ∀ i,0≤c i) {h : ℝ} (hh : h ∈ W 1)
local notation "b" => gradientDrift ν g ε c h
local notation "E" => gradientEndpoint ν g ε c h

local notation "Y" => gradientState ν g ε c h

omit [NeZero M] in
private theorem drive_shift (s : ℝ≥0) (w : Ω)
    (hw : ∀ i u,gradientBrownian i (gradientFuture s w) u=gradientFuture s w i u)
    (r : ℝ) (hr : 0≤r) :
    gradientDrive (gradientFuture s w) r-gradientDrive (gradientFuture s w) 0=
      gradientDrive w (s+r)-gradientDrive w s := by
  have z : ((s:ℝ)+r).toNNReal=s+r.toNNReal := by
    rw [Real.toNNReal_add s.coe_nonneg hr,Real.toNNReal_coe]
  have eq (i : Bool × I) (t : ℝ≥0) : gradientFuture s w i t=
      gradientBrownian i w (s+t)-gradientBrownian i w s := rfl
  ext i <;> simp only [gradientDrive,Prod.fst_sub,Prod.snd_sub,Pi.sub_apply,hw,z,
    Real.toNNReal_coe,Real.toNNReal_zero,eq,add_zero] <;> ring

include hg he hc hh
/-- One exceptional set for all initial states and all future times,
at each fixed restart time. -/
theorem gradient_state_restart (s : ℝ≥0) :
    ∀ᵐ w ∂P,∀ (x : Ph) (u : ℝ≥0),
      Y (s+u) x w=Y u (Y s x w) (gradientFuture s w) := by
  filter_upwards [gradient_future_realized s] with w hw
  intro x u
  let X := extendRecord (gradientPath ν g ε c h (gradientNoiseRecord (s+u) w) x)
  have cx : Continuous X := extend_record_cont _
  have cb := (smooth_gradient_drift (ν:=ν) (g:=g) (ε:=ε) (h:=h) c).continuous.comp cx
  have a := (gradient_record_drive (ν:=ν) hg he c hc hh x w (s+u)).2
  have e : X s=Y s x w := gradient_horizon hg he c hc hh x w (by simp)
  have r : IsRecord b (gradientDrive (gradientFuture s w)) (Y s x w) u
      (fun t => X ((s:ℝ)+t)) := by
    refine ⟨(cx.comp (continuous_const.add continuous_id)).continuousOn,?_⟩
    intro t ht
    have p := a s ⟨s.coe_nonneg,by simp⟩
    have q := a ((s:ℝ)+t) ⟨add_nonneg s.coe_nonneg ht.1,by
      rw [NNReal.coe_add]; exact add_le_add le_rfl ht.2⟩
    have d := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
      (f:=fun v => b (X v)) (cb.intervalIntegrable (0:ℝ) s)
      (cb.intervalIntegrable (s:ℝ) ((s:ℝ)+t))
    change X s=x+(∫ v in (0:ℝ)..(s:ℝ),b (X v))+_ at p
    change X ((s:ℝ)+t)=x+(∫ v in (0:ℝ)..((s:ℝ)+t),b (X v))+_ at q
    dsimp only
    rw [intervalIntegral.integral_comp_add_left (fun v => b (X v)) (s:ℝ),add_zero,
      drive_shift s w hw t ht.1,←e,p,q,←d]
    abel
  exact r.eqOn ((smooth_gradient_drift c).of_le (by simp))
    (gradient_drive_continuous _) (gradient_record_drive hg he c hc hh _ _ u)
    ⟨u.coe_nonneg,le_rfl⟩

/-- The restart keeps the initial weight and replaces only the future
drive by an independent copy. -/
theorem gradient_restart_law (σ : Measure Ph) [IsProbabilityMeasure σ] (s : ℝ≥0) :
    MeasurePreserving
      (fun z : Ph × Ω => ((z.1,Y s z.1 z.2),gradientFuture s z.2))
      (σ.prod P) (((σ.prod P).map (fun z => (z.1,Y s z.1 z.2))).prod P) := by
  let A := fun z : Ph × ThermalRecord n M s => (z.1,E z.2 s z.1)
  let m := (P).map (gradientNoiseRecord s)
  letI : IsProbabilityMeasure m := Measure.isProbabilityMeasure_map
    (gradient_noise_measurable s).aemeasurable
  have ma : Measurable A := measurable_fst.prodMk
    (continuous_gradient_endpoint hg he c hc hh s).measurable
  have t : MeasurePreserving A (σ.prod m) ((σ.prod P).map (fun z => (z.1,Y s z.1 z.2))) := by
    refine ⟨ma,?_⟩
    have e := (MeasurePreserving.id σ).prod
      (show MeasurePreserving (gradientNoiseRecord s) P m from ⟨gradient_noise_measurable s,rfl⟩)
    rw [←e.map_eq,Measure.map_map ma e.measurable]
    rfl
  exact (t.prod (MeasurePreserving.id P)).comp
    (((measurePreserving_prodAssoc σ m P).symm MeasurableEquiv.prodAssoc).comp
      ((MeasurePreserving.id σ).prod (gradient_noise_split s)))

end
end SlabHeat3D.Bonded
