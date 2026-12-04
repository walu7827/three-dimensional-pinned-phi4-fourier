import SlabHeat3D.InnerScaling
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Filter

def zoomPoint (u : Control) (o : Direction) (R : ℝ) (y : Direction) : PlanePoint :=
  (u,magnify o R y)

theorem zoom_smooth (u : Control) (o : Direction) (R : ℝ) :
    ContDiff ℝ ⊤ (zoomPoint u o R) := by
  unfold zoomPoint magnify
  fun_prop

variable {u : Control} {o y : Direction} {R : ℝ} {f : PlanePoint → ℝ}

theorem zoom_direction (hf : ContDiffAt ℝ ⊤ f (zoomPoint u o R y)) (k : ℝ) (d : Direction) :
    dir (fun w => k*f (zoomPoint u o R w)) d y=
      k*R*dir f (axis d) (zoomPoint u o R y) := by
  have i := (hasFDerivAt_const (𝕜 := ℝ) u y).prodMk
    (((hasFDerivAt_id y).const_smul R).const_add o)
  have g := ((hf.differentiableAt (by simp)).hasFDerivAt.comp y i).const_mul k
  unfold dir
  erw [g.fderiv]
  change k*(fderiv ℝ f (zoomPoint u o R y) (0,R • d))=_
  rw [show ((0,R • d) : PlanePoint)=R • axis d by simp [axis],map_smul,smul_eq_mul]
  ring

theorem zoom_hessian (hf : ContDiffAt ℝ ⊤ f (zoomPoint u o R y)) (hr : 0<R)
    (d e : Direction) :
    fderiv ℝ (fderiv ℝ (zoomPhase f u o R)) y d e=
      fderiv ℝ (fderiv ℝ f) (zoomPoint u o R y) (axis d) (axis e)/R := by
  have eq : zoomPhase f u o R=fun w => (R^3)⁻¹*f (zoomPoint u o R w) := by
    funext w
    rw [zoomPhase,div_eq_inv_mul]
    rfl
  have sm : ContDiffAt ℝ ⊤ (zoomPhase f u o R) y := by
    rw [eq]
    exact contDiffAt_const.mul (hf.comp y (zoom_smooth u o R).contDiffAt)
  have k : dir (zoomPhase f u o R) e =ᶠ[𝓝 y]
      fun w => (R^3)⁻¹*R*dir f (axis e) (zoomPoint u o R w) := by
    filter_upwards [(zoom_smooth u o R).continuous.continuousAt.tendsto.eventually
      (hf.eventually (by simp))] with w hw
    rw [eq]
    exact zoom_direction hw _ e
  rw [←dir_second sm]
  have l := DFunLike.congr_fun (k.fderiv_eq (𝕜 := ℝ)) d
  refine l.trans ?_
  change dir (fun w => (R^3)⁻¹*R*dir f (axis e) (zoomPoint u o R w)) d y=_
  rw [zoom_direction (dir_smooth hf _),dir_second hf]
  field_simp

end Dispersion

end
end SlabHeat3D
