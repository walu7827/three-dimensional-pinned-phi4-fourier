import SlabHeat3D.GradientEvolution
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
local notation "Conf" => Field n M
local notation "Ph" => Phase n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "W" => Set.Icc (0:ℝ)

open ProbabilityTheory
open scoped NNReal ENNReal ContDiff
local notation "Ω" => GradientNoise n M
variable (c : Field n M) (hc : ∀ i,0≤c i) {h : ℝ} (hh : h ∈ W 1)
local notation "b" => gradientDrift ν g ε c h
local notation "E" => gradientEndpoint ν g ε c h

variable {T : ℝ≥0}
local notation "R" => ThermalRecord n M T
local notation "X" => gradientPath ν g ε c h

/-- The endpoint as a function of an unrestricted auxiliary time. -/
def gradientState (ν g ε : ℝ) (c : Conf) (h : ℝ) (s : ℝ≥0) (x : Ph) (w : Ω) :=
  gradientEndpoint ν g ε c h (gradientNoiseRecord s w) s x

local notation "Y" => gradientState ν g ε c h

include hg he hc hh

theorem smooth_joint_gradient :
    ContDiff ℝ ∞ (fun z : Ph × R => X z.2 z.1) := by
  let L : R →L[ℝ] Ph := ContinuousMap.evalCLM ℝ (projIcc 0 (T:ℝ) T.coe_nonneg 0)
  have d : ContDiff ℝ ∞ (fun z : Ph × R =>
      constantPhase T z.1+(z.2-constantPhase T (L z.2))) := by fun_prop
  exact (smooth_gradient_solve hg he c hc hh).comp d

theorem continuous_gradient_endpoint (s : ℝ) :
    Continuous (fun z : Ph × R => E z.2 s z.1) :=
  ((ContinuousMap.evalCLM ℝ (projIcc 0 (T:ℝ) T.coe_nonneg s) : R →L[ℝ] Ph).continuous).comp
    (smooth_joint_gradient (ν:=ν) hg he c hc hh).continuous

theorem measurable_gradient_state (s : ℝ≥0) :
    Measurable (fun z : Ph × Ω => Y s z.1 z.2) :=
  (continuous_gradient_endpoint (ν:=ν) hg he c hc hh s).measurable.comp
    (measurable_fst.prodMk ((gradient_noise_measurable s).comp measurable_snd))

theorem gradient_record_drive (x : Ph) (w : Ω) (L : ℝ≥0) :
    IsRecord b (gradientDrive w) x L
      (extendRecord (X (gradientNoiseRecord L w) x)) := by
  have a := gradient_path_record (ν:=ν) hg he c hc hh (gradientNoiseRecord L w) x
  refine ⟨a.1,fun t ht => ?_⟩
  rw [a.2 t ht,gradient_noise_record_at _ _ ht,
    gradient_noise_record_at _ _ (show (0:ℝ) ∈ W L from ⟨le_rfl,L.coe_nonneg⟩)]

/-- A longer window does not change the state at s. -/
theorem gradient_horizon (x : Ph) (w : Ω) {s : ℝ≥0} (hs : s≤T) :
    E (gradientNoiseRecord T w) s x=Y s x w := by
  have a := gradient_record_drive (ν:=ν) hg he c hc hh x w T
  have sub : W (s:ℝ) ⊆ W T := Set.Icc_subset_Icc_right hs
  have d : IsRecord b (gradientDrive w) x s
      (extendRecord (X (gradientNoiseRecord T w) x)) :=
    ⟨a.1.mono sub,fun t ht => a.2 t (sub ht)⟩
  exact d.eqOn ((smooth_gradient_drift c).of_le (by simp)) (gradient_drive_continuous w)
    (gradient_record_drive hg he c hc hh x w s) ⟨s.coe_nonneg,le_rfl⟩

theorem gradient_horizon_real (x : Ph) (w : Ω) {s : ℝ} (hs : s ∈ W T) :
    E (gradientNoiseRecord T w) s x=Y s.toNNReal x w := by
  have a := gradient_horizon (ν:=ν) hg he c hc hh x w
    (Real.toNNReal_le_iff_le_coe.mpr hs.2)
  rwa [Real.coe_toNNReal _ hs.1] at a

theorem gradient_state_zero (x : Ph) (w : Ω) : Y 0 x w=x := by
  have a := (gradient_record_drive (ν:=ν) hg he c hc hh x w 0).2 0 (by simp)
  simpa [gradientState,gradientEndpoint] using a

end
end SlabHeat3D.Bonded
