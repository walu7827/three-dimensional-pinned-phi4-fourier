import SlabHeat3D.GradientPairContinuity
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
local notation "Ph" => Phase n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "W" => Set.Icc (0:ℝ)

open ProbabilityTheory
open scoped NNReal ENNReal ContDiff
local notation "TG" => Function.HasTemperateGrowth
variable (c : Field n M) (hc : ∀ i,0≤c i) {h : ℝ} (hh : h ∈ W 1)
local notation "E" => gradientEndpoint ν g ε c h

variable {T : ℝ≥0}
local notation "R" => ThermalRecord n M T
local notation "X" => gradientPath ν g ε c h
local notation "Y" => gradientTangent ν g ε c h
include hg he hc hh

theorem continuous_gradient_tangent (v : Ph) :
    Continuous (fun z : Ph × R => Y z.2 z.1 v) := by
  let A := fun z : Ph × R => X z.2 z.1
  have a : ContDiff ℝ ∞ A := smooth_joint_gradient hg he c hc hh
  have eq (z : Ph × R) : Y z.2 z.1 v=fderiv ℝ A z (v,0) := by
    have e := ((a.differentiable (by simp)) z).hasFDerivAt.comp z.1
      ((hasFDerivAt_id (𝕜:=ℝ) z.1).prodMk (hasFDerivAt_const z.2 z.1))
    exact DFunLike.congr_fun e.fderiv v
  simp_rw [eq]
  exact (a.fderiv_right (m:=∞) (by simp)).continuous.clm_apply continuous_const

theorem continuous_gradient_pullback {f : Ph → ℝ} (hf : TG f) (v : Ph) :
    Continuous (fun z : ℝ × (Ph × R) => fderiv ℝ (f ∘ E z.2.2 z.1) z.2.1 v) := by
  simp_rw [gradient_pullback hg he c hc hh hf]
  have ev : Continuous (fun z : ℝ × R => extendRecord z.2 z.1) :=
    continuous_snd.eval (continuous_projIcc.comp continuous_fst)
  have a := ev.comp (continuous_fst.prodMk
    ((smooth_joint_gradient (ν:=ν) (T:=T) hg he c hc hh).continuous.comp
      (show Continuous (@Prod.snd ℝ (Ph × R)) from continuous_snd)))
  have d := ev.comp (continuous_fst.prodMk
    ((continuous_gradient_tangent (ν:=ν) (T:=T) hg he c hc hh v).comp
      (show Continuous (@Prod.snd ℝ (Ph × R)) from continuous_snd)))
  exact ((hf.1.fderiv_right (m:=∞) (by simp)).continuous.comp a).clm_apply d

theorem continuous_gradient_pair {f l : Ph → ℝ} (hf : TG f) (hl : TG l) :
    Continuous (fun z : ℝ × (Ph × R) => gradientPair ν g ε c h f l z.1 z.2.1 z.2.2) := by
  have a (v : Ph) := continuous_gradient_pullback (ν:=ν) (T:=T) hg he c hc hh hf v
  have d (v : Ph) : Continuous (fun z : ℝ × (Ph × R) => fderiv ℝ l z.2.1 v) :=
    (phase_direction_temperate hl v).1.continuous.comp (continuous_fst.comp continuous_snd)
  exact continuous_finset_sum _ fun i _ =>
    ((a (Pi.single i 1,0)).mul (d _)).add ((a (momentumDirection i)).mul (d _))

end
end SlabHeat3D.Bonded
