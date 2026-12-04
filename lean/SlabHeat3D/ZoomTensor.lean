import SlabHeat3D.FixedBoxReduction
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Filter
namespace JetNorm
@[reducible] scoped instance triNorm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (E := E) (F := E →L[ℝ] E →L[ℝ] ℝ)
    (σ₁₂ := RingHom.id ℝ)
@[reducible] scoped instance triSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (E := E) (F := E →L[ℝ] E →L[ℝ] ℝ)
    (σ₁₂ := RingHom.id ℝ)
@[reducible] scoped instance quadNorm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (E := E) (F := E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (σ₁₂ := RingHom.id ℝ)
@[reducible] scoped instance quadSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (E := E) (F := E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (σ₁₂ := RingHom.id ℝ)
end JetNorm
open scoped JetNorm
set_option maxHeartbeats 1000000

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E → ℝ} {p : E}

abbrev thirdMap (f : E → ℝ) : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ := tensor3 f
abbrev tensor4 (f : E → ℝ) : E → E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ :=
  fderiv ℝ (thirdMap f)

theorem third_smooth (h : ContDiffAt ℝ ⊤ f p) : ContDiffAt ℝ ⊤ (thirdMap f) p :=
  ((h.fderiv_right (m := ⊤) le_top).fderiv_right (m := ⊤) le_top).fderiv_right le_top

theorem fourth_smooth (h : ContDiffAt ℝ ⊤ f p) : ContDiffAt ℝ ⊤ (tensor4 f) p :=
  (third_smooth h).fderiv_right le_top

theorem eval_third (h : ContDiffAt ℝ ⊤ f p) (a b c d : E) :
    dir (fun x => tensor3 f x b c d) a p=tensor4 f p a b c d := by
  have h₁ := third_smooth h
  have h₂ := ContDiffAt.clm_apply (𝕜 := ℝ) (E := E) (F := E) (f := thirdMap f) (x := p) (n := ⊤) (G := E →L[ℝ] E →L[ℝ] ℝ) h₁ (contDiffAt_const (c := b))
  have h₃ := h₂.clm_apply (contDiffAt_const (c := c))
  change fderiv ℝ (fun x => thirdMap f x b c d) p a=_
  rw [eval_fixed _ (h₃.differentiableAt (by simp)),eval_fixed _ (h₂.differentiableAt (by simp)),
    eval_fixed _ (h₁.differentiableAt (by simp))]
end

variable {u : Control} {o y : Direction} {R : ℝ} {f : PlanePoint → ℝ}

theorem zoom_phase_smooth (hf : ContDiffAt ℝ ⊤ f (zoomPoint u o R y)) :
    ContDiffAt ℝ ⊤ (zoomPhase f u o R) y :=
  (hf.comp y (zoom_smooth u o R).contDiffAt).div_const _

theorem zoom_third (hf : ContDiffAt ℝ ⊤ f (zoomPoint u o R y)) (hr : 0<R)
    (a b c : Direction) :
    tensor3 (zoomPhase f u o R) y a b c=
      tensor3 f (zoomPoint u o R y) (axis a) (axis b) (axis c) := by
  have k : dir (dir (zoomPhase f u o R) c) b =ᶠ[𝓝 y]
      fun w => R⁻¹*dir (dir f (axis c)) (axis b) (zoomPoint u o R w) := by
    filter_upwards [(zoom_smooth u o R).continuous.continuousAt.tendsto.eventually
      (hf.eventually (by simp))] with w hw
    rw [dir_second (zoom_phase_smooth hw),zoom_hessian hw hr,dir_second hw,div_eq_inv_mul]
  rw [←dir_third (zoom_phase_smooth hf)]
  refine (DFunLike.congr_fun (k.fderiv_eq (𝕜 := ℝ)) a).trans ?_
  change dir (fun w => R⁻¹*dir (dir f (axis c)) (axis b) (zoomPoint u o R w)) a y=_
  rw [zoom_direction (dir_smooth (dir_smooth hf _) _),dir_third hf,inv_mul_cancel₀ hr.ne',one_mul]

theorem zoom_fourth (hf : ContDiffAt ℝ ⊤ f (zoomPoint u o R y)) (hr : 0<R)
    (a b c d : Direction) :
    tensor4 (zoomPhase f u o R) y a b c d=
      R*tensor4 f (zoomPoint u o R y) (axis a) (axis b) (axis c) (axis d) := by
  let g := fun x => tensor3 f x (axis b) (axis c) (axis d)
  have sm : ContDiffAt ℝ ⊤ g (zoomPoint u o R y) :=
    (((third_smooth hf).clm_apply (G := PlanePoint →L[ℝ] PlanePoint →L[ℝ] ℝ) contDiffAt_const).clm_apply contDiffAt_const).clm_apply
      contDiffAt_const
  have k : (fun w => tensor3 (zoomPhase f u o R) w b c d) =ᶠ[𝓝 y]
      fun w => 1*g (zoomPoint u o R w) := by
    filter_upwards [(zoom_smooth u o R).continuous.continuousAt.tendsto.eventually
      (hf.eventually (by simp))] with w hw
    rw [one_mul,zoom_third hw hr]
  rw [←eval_third (zoom_phase_smooth hf)]
  refine (DFunLike.congr_fun (k.fderiv_eq (𝕜 := ℝ)) a).trans ?_
  change dir (fun w => 1*g (zoomPoint u o R w)) a y=_
  rw [zoom_direction sm,one_mul]
  exact congrArg (R*·) (eval_third hf _ _ _ _)

end Dispersion

end
end SlabHeat3D
