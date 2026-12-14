import SlabHeat3D.GradientInput
import SlabHeat3D.Bonded.Base
import SlabHeat3D.Bonded.Energy
import SlabHeat3D.Bonded.GibbsPositions
import SlabHeat3D.Bonded.GibbsSource
import SlabHeat3D.Bonded.GibbsTemperate
import SlabHeat3D.Bonded.GradientBarrier
import SlabHeat3D.Bonded.GradientCurve
import SlabHeat3D.Bonded.GradientDrift
import SlabHeat3D.Bonded.GradientExistence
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
import SlabHeat3D.Bonded.SlabParabolic
import SlabHeat3D.Bonded.SlabStiffnessRows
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
local notation "Conf" => Field n M
local notation "Ph" => Phase n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "W" => Set.Icc (0:ℝ)

open scoped ContDiff NNReal
variable {T : ℝ≥0}
local notation "J" => Set.Icc (0:ℝ) (T:ℝ)
local notation "R" => ThermalRecord n M T
variable (c : Field n M) (hc : ∀ i,0≤c i) {h : ℝ} (hh : h ∈ W 1)
local notation "b" => gradientDrift ν g ε c h
local notation "F" => gradientCurve ν g ε c h

def gradientInput (ν g ε : ℝ) (c : Conf) (h : ℝ) (X : R) : R :=
  X-recordPrimitive (gradientCurve ν g ε c h X)

def gradientAlong (ν g ε : ℝ) (c : Conf) (h : ℝ) (X : R) : C(J,Ph →L[ℝ] Ph) :=
  ⟨_,((smooth_gradient_drift (ν:=ν) (g:=g) (ε:=ε) (h:=h) c).fderiv_right
    (m:=∞) (by simp)).continuous.comp X.continuous⟩

local notation "G" => gradientInput ν g ε c h

theorem smooth_gradient_input : ContDiff ℝ ∞ (G : R → R) := by
  have p : ContDiff ℝ ∞ (recordPrimitive : R →L[ℝ] R) := ContinuousLinearMap.contDiff _
  exact contDiff_id.sub (p.comp (smooth_gradient_curve c))

theorem gradient_input_derivative (X Y : R) :
    fderiv ℝ G X Y=Y-recordPrimitive (recordAction (gradientAlong ν g ε c h X) Y) := by
  have p := (recordPrimitive : R →L[ℝ] R).hasFDerivAt (x:=F X)
  have d := ((smooth_gradient_curve (ν:=ν) (g:=g) (ε:=ε) (h:=h) c).differentiable
    (by simp) X).hasFDerivAt
  have e : fderiv ℝ F X Y=recordAction (gradientAlong ν g ε c h X) Y :=
    ContinuousMap.ext (gradient_curve_derivative c X Y)
  change fderiv ℝ (id - ((recordPrimitive : R →L[ℝ] R) ∘ F)) X Y=_
  rw [((hasFDerivAt_id X).sub (p.comp X d)).fderiv]
  exact congrArg (fun Z => Y-recordPrimitive Z) e

theorem gradient_input_regular (X : R) : Function.Bijective (fderiv ℝ G X) := by
  change Function.Bijective (fun Y => fderiv ℝ G X Y)
  simp_rw [gradient_input_derivative]
  exact record_linear_bijective _

theorem gradient_input_solution (X w : R) (e : G X=w) :
    IsRecord b (extendRecord w) (extendRecord w 0) T (extendRecord X) := by
  refine ⟨(extend_record_cont X).continuousOn,?_⟩
  intro t ht
  let u : J := ⟨t,ht⟩
  have z := record_integral_eq (F X) (fun r => b (extendRecord X r))
    (fun s => by dsimp only; rw [extend_record_at]; rfl) u
  have a : X u-recordPrimitive (F X) u=w u := DFunLike.congr_fun e u
  change extendRecord X u=extendRecord w 0+(∫ r in (0:ℝ)..(u:ℝ), b (extendRecord X r))+
    (extendRecord w u-extendRecord w 0)
  rw [extend_record_at,extend_record_at,←z,←a]
  abel

theorem gradient_input_injective : Function.Injective (G : R → R) := by
  intro X Y e
  have z := (gradient_input_solution c X _ e).eqOn
    ((smooth_gradient_drift c).of_le (by simp)) (extend_record_cont _)
    (gradient_input_solution c Y _ rfl)
  exact ContinuousMap.ext (fun t => (extend_record_at X t).symm.trans
    ((z t.property).trans (extend_record_at Y t)))

include hg he hc hh in
theorem gradient_input_surjective : Function.Surjective (G : R → R) := by
  intro w
  obtain ⟨x,hx⟩ := gradient_record_exists (ν:=ν) hg he c hc hh (extendRecord w)
    (extend_record_cont w) T.coe_nonneg
  let X : R := ⟨fun t => x t,continuousOn_iff_continuous_restrict.mp hx.1⟩
  refine ⟨X,ContinuousMap.ext fun t => ?_⟩
  change x t-recordPrimitive (F X) t=w t
  rw [record_integral_eq (F X) (fun s => b (x s)) (fun _ => rfl),hx.2 t t.property,
    extend_record_at]
  abel

end
end SlabHeat3D.Bonded
