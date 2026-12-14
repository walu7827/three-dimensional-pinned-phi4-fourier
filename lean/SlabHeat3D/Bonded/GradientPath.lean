import SlabHeat3D.GradientPath
import SlabHeat3D.Bonded.Base
import SlabHeat3D.Bonded.Energy
import SlabHeat3D.Bonded.GibbsPositions
import SlabHeat3D.Bonded.GibbsSource
import SlabHeat3D.Bonded.GibbsTemperate
import SlabHeat3D.Bonded.GradientBarrier
import SlabHeat3D.Bonded.GradientCurve
import SlabHeat3D.Bonded.GradientDrift
import SlabHeat3D.Bonded.GradientExistence
import SlabHeat3D.Bonded.GradientInput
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

/-- Solve the additive equation for the entire input record. -/
def gradientSolve (ν g ε : ℝ) (c : Conf) (h : ℝ) : R → R :=
  Function.invFun (gradientInput ν g ε c h)

/-- The supplied continuous drive already includes the diffusion factor.
Subtract its initial value so that the initial state is exactly x. -/
def gradientPath (ν g ε : ℝ) (c : Conf) (h : ℝ) (w : R) (x : Ph) : R :=
  gradientSolve ν g ε c h (constantPhase T x+(w-constantPhase T (extendRecord w 0)))

def gradientTangent (ν g ε : ℝ) (c : Conf) (h : ℝ) (w : R) (x v : Ph) : R :=
  fderiv ℝ (gradientPath ν g ε c h w) x v

local notation "G" => gradientInput ν g ε c h
local notation "X" => gradientPath ν g ε c h
local notation "Y" => gradientTangent ν g ε c h
include hg he hc hh

theorem gradient_solve_input (w : R) : G (gradientSolve ν g ε c h w)=w :=
  Function.rightInverse_invFun (gradient_input_surjective hg he c hc hh) w

theorem smooth_gradient_solve : ContDiff ℝ ∞ (gradientSolve ν g ε c h : R → R) := by
  apply smooth_lift_of_unique (smooth_gradient_input c) (gradient_input_injective c)
    (gradient_input_regular c)
  rw [show G ∘ gradientSolve ν g ε c h=id from funext (gradient_solve_input hg he c hc hh)]
  exact contDiff_id

theorem smooth_gradient_path (w : R) : ContDiff ℝ ∞ (X w) :=
  (smooth_gradient_solve hg he c hc hh).comp
    ((show ContDiff ℝ ∞ (constantPhase (n:=n) (M:=M) T) from
      ContinuousLinearMap.contDiff _).add contDiff_const)

theorem gradient_path_record (w : R) (x : Ph) :
    IsRecord b (extendRecord w) x T (extendRecord (X w x)) := by
  let z := constantPhase T x+(w-constantPhase T (extendRecord w 0))
  have a := gradient_input_solution c (X w x) z (gradient_solve_input hg he c hc hh z)
  refine ⟨a.1,fun t ht => ?_⟩
  rw [a.2 t ht]
  have eq (s : ℝ) : extendRecord z s=x+(extendRecord w s-extendRecord w 0) := rfl
  rw [eq,eq]
  abel

theorem gradient_tangent_equation (w : R) (x v : Ph) :
    Y w x v-recordPrimitive (recordAction (gradientAlong ν g ε c h (X w x)) (Y w x v))=
      constantPhase T v := by
  have a := (((smooth_gradient_input (ν:=ν) (T:=T) (g:=g) (ε:=ε) (h:=h) c).differentiable
    (by simp)) (X w x)).hasFDerivAt.comp x
      (((smooth_gradient_path hg he c hc hh w).differentiable (by simp)) x).hasFDerivAt
  rw [show G ∘ X w=fun y => constantPhase T y+(w-constantPhase T (extendRecord w 0))
    from funext (fun _ => gradient_solve_input hg he c hc hh _)] at a
  have d := (constantPhase (n:=n) (M:=M) T).hasFDerivAt (x:=x)
  have e := DFunLike.congr_fun (a.unique (d.add_const _)) v
  rw [ContinuousLinearMap.comp_apply,gradient_input_derivative] at e
  exact e

theorem gradient_tangent_record (w : R) (x v : Ph) {s : ℝ} (hs : s ∈ J) :
    extendRecord (Y w x v) s=v+
      ∫ t in (0:ℝ)..s,fderiv ℝ b (extendRecord (X w x) t) (extendRecord (Y w x v) t) := by
  let u : J := ⟨s,hs⟩
  let A := recordAction (gradientAlong ν g ε c h (X w x)) (Y w x v)
  have z : Y w x v u-recordPrimitive A u=v :=
    DFunLike.congr_fun (gradient_tangent_equation hg he c hc hh w x v) u
  have e := record_integral_eq A
    (fun t => fderiv ℝ b (extendRecord (X w x) t) (extendRecord (Y w x v) t))
    (fun t => by dsimp only; rw [extend_record_at,extend_record_at]; rfl) u
  exact (extend_record_at (Y w x v) u).trans ((sub_eq_iff_eq_add.mp z).trans
    (congrArg (v+·) e))

theorem gradient_tangent_deriv (w : R) (x v : Ph) {s : ℝ} (hs : s ∈ J) :
    HasDerivWithinAt (extendRecord (Y w x v))
      (fderiv ℝ b (extendRecord (X w x) s) (extendRecord (Y w x v) s)) J s := by
  have a : ContDiff ℝ ∞ b := smooth_gradient_drift c
  have d := (((a.fderiv_right (m:=∞) (by simp)).continuous.comp
    (extend_record_cont (X w x))).clm_apply (extend_record_cont (Y w x v)))
  have e := (intervalIntegral.integral_hasDerivAt_right (a:=0) («b»:=s)
    (d.intervalIntegrable ..) d.aestronglyMeasurable.stronglyMeasurableAtFilter d.continuousAt).const_add v
  exact e.hasDerivWithinAt.congr_of_mem (fun _ ht => gradient_tangent_record hg he c hc hh w x v ht) hs

end
end SlabHeat3D.Bonded
