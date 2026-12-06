import SlabHeat3D.RecordEquation
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
open scoped ContDiff
variable {T : ℝ≥0}
local notation "H" => Icc (0:ℝ) (T:ℝ)
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "R" => ThermalRecord n M T

theorem varying_drift {ν g ε : ℝ} {X Y : Phase n M → Phase n M}
    (hx : ContDiff ℝ ∞ X) (hy : ContDiff ℝ ∞ Y) (x v : Phase n M) :
    fderiv ℝ (fun a => fderiv ℝ (slabDrift ν g ε) (X a) (Y a)) x v =
      fderiv ℝ (slabDrift ν g ε) (X x) (fderiv ℝ Y x v) -
      (0,fun i => 6*ε*(X x).1 i*(fderiv ℝ X x v).1 i*(Y x).1 i) := by
  let D := fderiv ℝ (slabDrift (n:=n) (M:=M) ν g ε)
  have d : Differentiable ℝ D :=
    ((smooth_slabDrift ν g ε).fderiv_right (m:=∞) (by simp)).differentiable (by simp)
  have a := (d (X x)).hasFDerivAt
  have b := ((hx.differentiable (by simp)) x).hasFDerivAt
  have c := ((hy.differentiable (by simp)) x).hasFDerivAt
  have k := a.clm_apply (hasFDerivAt_const (Y x) (X x))
  have e := slabDrift_second_tangent ν g ε (X x) (Y x) (fderiv ℝ X x v)
  change fderiv ℝ (fun y => D y (Y x)) (X x) _=_ at e
  rw [k.fderiv] at e
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.zero_apply,map_zero,zero_add,ContinuousLinearMap.flip_apply] at e
  change fderiv ℝ (fun y => (D ∘ X) y (Y y)) x v=_
  rw [((a.comp x b).clm_apply c).fderiv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply,e,sub_eq_add_neg]
  rfl

def curvatureLoad (ε : ℝ) (X Y : R) : R :=
  ⟨fun t => (0,fun i => 6*ε*(X t).1 i*(Y t).1 i*(Y t).1 i),by
    apply continuous_const.prodMk
    apply continuous_pi
    intro i
    have a := (continuous_apply i).comp X.continuous.fst
    have b := (continuous_apply i).comp Y.continuous.fst
    exact ((continuous_const.mul a).mul b).mul b⟩

theorem eval_direction {X : Phase n M → R} (h : ContDiff ℝ ∞ X) (t : H) (x v : Phase n M) :
    fderiv ℝ (fun a => X a t) x v=fderiv ℝ X x v t := by
  let L : R →L[ℝ] Phase n M := ContinuousMap.evalCLM ℝ t
  exact DFunLike.congr_fun (L.hasFDerivAt.comp x
    ((h.differentiable (by simp)) x).hasFDerivAt).fderiv v

theorem action_smooth {X Y : Phase n M → R} (ν g ε : ℝ)
    (hx : ContDiff ℝ ∞ X) (hy : ContDiff ℝ ∞ Y) :
    ContDiff ℝ ∞ (fun a => recordAction (driftAlong ν g ε (X a)) (Y a)) := by
  have e (a : Phase n M) : recordAction (driftAlong ν g ε (X a)) (Y a)=
      fderiv ℝ (driftCurve ν g ε) (X a) (Y a) :=
    (ContinuousMap.ext (drift_curve_derivative ν g ε (X a) (Y a))).symm
  simp_rw [e]
  exact (((drift_curve_smooth (n:=n) (M:=M) (T:=T) ν g ε).fderiv_right
    (m:=∞) (by simp)).comp hx).clm_apply hy

theorem action_derivative {X Y : Phase n M → R} (ν g ε : ℝ)
    (hx : ContDiff ℝ ∞ X) (hy : ContDiff ℝ ∞ Y) (x v : Phase n M)
    (h : fderiv ℝ X x v=Y x) :
    fderiv ℝ (fun a => recordAction (driftAlong ν g ε (X a)) (Y a)) x v=
      recordAction (driftAlong ν g ε (X x)) (fderiv ℝ Y x v)-curvatureLoad ε (X x) (Y x) := by
  apply ContinuousMap.ext
  intro t
  let L : R →L[ℝ] Phase n M := ContinuousMap.evalCLM ℝ t
  have c : ContDiff ℝ ∞ L := ContinuousLinearMap.contDiff _
  rw [←eval_direction (action_smooth ν g ε hx hy)]
  have e := varying_drift (ν:=ν) (g:=g) (ε:=ε) (c.comp hx) (c.comp hy) x v
  change fderiv ℝ (fun a => fderiv ℝ (slabDrift ν g ε) (X a t) (Y a t)) x v=
    fderiv ℝ (slabDrift ν g ε) (X x t) (fderiv ℝ (fun a => Y a t) x v) -
    (0,fun i => 6*ε*(X x t).1 i*(fderiv ℝ (fun a => X a t) x v).1 i*(Y x t).1 i) at e
  rw [eval_direction hy,eval_direction hx,h] at e
  exact e


end
end SlabHeat3D
