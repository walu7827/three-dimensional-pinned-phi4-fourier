import SlabHeat3D.GradientCurve
import SlabHeat3D.Bonded.Base
import SlabHeat3D.Bonded.Energy
import SlabHeat3D.Bonded.GibbsPositions
import SlabHeat3D.Bonded.GibbsSource
import SlabHeat3D.Bonded.GibbsTemperate
import SlabHeat3D.Bonded.GradientDrift
import SlabHeat3D.Bonded.HartreePhysicalDrift
import SlabHeat3D.Bonded.HartreeSlab
import SlabHeat3D.Bonded.LatticePolynomial
import SlabHeat3D.Bonded.Nonexplosion
import SlabHeat3D.Bonded.PotentialWork
import SlabHeat3D.Bonded.Preparation
import SlabHeat3D.Bonded.PreparedMoment
import SlabHeat3D.Bonded.QuarticHessian
import SlabHeat3D.Bonded.Slab
import SlabHeat3D.Bonded.SlabGreenComparison
import SlabHeat3D.Bonded.StaticInterpolation
import SlabHeat3D.Bonded.StaticNormalization
import SlabHeat3D.Bonded.StaticParts
import SlabHeat3D.Bonded.StaticScore
import SlabHeat3D.Bonded.Trajectory
namespace SlabHeat3D.Bonded
open Finset Matrix Filter MeasureTheory Set
open scoped Matrix Real Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
variable [BondWeights n]
local notation "I" => Site n M
local notation "Conf" => Field n M
local notation "Ph" => Phase n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)

open scoped ContDiff NNReal
variable {T : ℝ≥0}
local notation "J" => Set.Icc (0:ℝ) (T:ℝ)
local notation "R" => ThermalRecord n M T
variable (c : Field n M) {h : ℝ}
local notation "b" => gradientDrift ν g ε c h

def gradientCurve (ν g ε : ℝ) (c : Conf) (h : ℝ) (X : R) : R :=
  ⟨_,(smooth_gradient_drift (ν:=ν) (g:=g) (ε:=ε) (h:=h) c).continuous.comp X.continuous⟩

theorem gradient_cubic_split (x : Ph) :
    b x=fderiv ℝ b 0 x-∑ i,pushPosition i (h*ε*x.1 i^3) := by
  rw [gradient_drift_linearization]
  apply Prod.ext
  · funext j
    rw [gradient_drift_position]
    simp [pushPosition,Prod.fst_sum,Finset.sum_apply,Pi.single_apply,mul_ite,gradientDamping]
    ring
  · rw [gradient_drift_momentum]
    simp [pushPosition,Prod.snd_sum]

local notation "F" => gradientCurve ν g ε c h

theorem gradient_curve_polynomial (X : R) :
    F X=recordMap (fderiv ℝ b 0) X-
      ∑ i,recordMap (pushPosition i) ((h*ε) • (recordMap (siteQ i) X)^3) := by
  apply ContinuousMap.ext
  intro t
  rw [ContinuousMap.sub_apply,ContinuousMap.sum_apply]
  change b (X t)=fderiv ℝ b 0 (X t)-
    ∑ i,pushPosition i (((h*ε) • (recordMap (siteQ i) X)^3) t)
  simp only [ContinuousMap.smul_apply,ContinuousMap.pow_apply,smul_eq_mul]
  exact gradient_cubic_split c (X t)

theorem smooth_gradient_curve : ContDiff ℝ ∞ (F : R → R) := by
  rw [funext (gradient_curve_polynomial (T:=T) (ν:=ν) (g:=g) (ε:=ε) (h:=h) c)]
  apply ContDiff.sub (ContinuousLinearMap.contDiff _)
  apply ContDiff.sum
  intro i _
  let L : C(J,ℝ) →L[ℝ] R := recordMap (pushPosition i)
  let Q : R →L[ℝ] C(J,ℝ) := recordMap (siteQ i)
  have hl : ContDiff ℝ ∞ L := ContinuousLinearMap.contDiff _
  have hq : ContDiff ℝ ∞ Q := ContinuousLinearMap.contDiff _
  exact hl.comp ((show ContDiff ℝ ∞ (fun _ : R => h*ε) from contDiff_const).smul (hq.pow 3))

theorem gradient_curve_derivative (X Y : R) (t : J) :
    fderiv ℝ F X Y t=fderiv ℝ b (X t) (Y t) := by
  let L : R →L[ℝ] Ph := ContinuousMap.evalCLM ℝ t
  have a := L.hasFDerivAt.comp X
    (((smooth_gradient_curve (ν:=ν) (g:=g) (ε:=ε) (h:=h) c).differentiable (by simp)) X).hasFDerivAt
  have e := (((smooth_gradient_drift (ν:=ν) (g:=g) (ε:=ε) (h:=h) c).differentiable
    (by simp)) (L X)).hasFDerivAt.comp X L.hasFDerivAt
  exact DFunLike.congr_fun (a.unique e) Y

end
end SlabHeat3D.Bonded
