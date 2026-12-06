import SlabHeat3D.RidgeBox
import SlabHeat3D.SquareParts
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion
open Set

variable {b : Control} {δ : ℝ} {f : LinePoint → ℝ} {w : AngularPoint → ℂ}

theorem plane_parts_y (h : RidgeBox b δ f w) (sm : ContDiff ℝ 3 w)
    (u : Control) (s j t : ℝ) {L : ℝ → ℂ} (l : Continuous L) :
    (∫ x, planeWave u s L (quadOsc j t) w x)=
      -(∫ x, planeWave u s L (quadInt j t) (axisD ey w) x) := by
  have d : ContDiff ℝ 2 (axisD ey w) := axis_smooth sm (by norm_num) _
  have a := plane_integrable h sm.continuous u s l (quad_cont j t)
  have k := plane_integrable (h.axis ey) d.continuous u s l (quad_int_cont j t)
  erw [integral_prod _ a,integral_prod _ k,←integral_neg]
  congr 1
  funext x
  have eq := square_parts j t (w := fun y => w (u,s,x,y)) (d := fun y => axisD ey w (u,s,x,y))
    (fun y => (sm.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt y
      ((hasDerivAt_const y u).prodMk ((hasDerivAt_const y s).prodMk
        ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y)))))
    (d.continuous.comp (by fun_prop : Continuous (fun y : ℝ => (u,s,x,y))))
    (by
      intro y hy
      have o : ¬ridgeRoom b δ f (u,s,x,y) := fun r => hy.not_gt r.2.2.2.1
      exact ⟨h.out o,(h.axis ey).out o⟩)
  simp only [planeWave,integral_const_mul,eq,mul_neg]

theorem plane_parts_x (h : RidgeBox b δ f w) (sm : ContDiff ℝ 2 w)
    (u : Control) (s i t : ℝ) {R : ℝ → ℂ} (r : Continuous R) :
    (∫ x, planeWave u s (quadOsc i t) R w x)=
      -(∫ x, planeWave u s (quadInt i t) R (axisD ex w) x) := by
  have d : ContDiff ℝ 1 (axisD ex w) := axis_smooth sm (by norm_num) _
  have a := plane_integrable h sm.continuous u s (quad_cont i t) r
  have k := plane_integrable (h.axis ex) d.continuous u s (quad_int_cont i t) r
  erw [integral_prod_symm _ a,integral_prod_symm _ k,←integral_neg]
  congr 1
  funext y
  have eq := square_parts i t (w := fun x => w (u,s,x,y)) (d := fun x => axisD ex w (u,s,x,y))
    (fun x => (sm.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_const x u).prodMk ((hasDerivAt_const x s).prodMk
        ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y)))))
    (d.continuous.comp (by fun_prop : Continuous (fun x : ℝ => (u,s,x,y))))
    (by
      intro x hx
      have o : ¬ridgeRoom b δ f (u,s,x,y) := fun r => hx.not_gt r.2.2.1
      exact ⟨h.out o,(h.axis ex).out o⟩)
  simp only [planeWave,mul_left_comm (quadOsc i t _) (R y),mul_left_comm (quadInt i t _) (R y),
    integral_const_mul,eq,mul_neg]

theorem square_wave (f : LinePoint → ℝ) (i j : ℝ) (u : Control) (t : ℝ)
    (w : AngularPoint → ℂ) :
    localWave (squarePhase f i j) u t w=ridgeWave f u t (quadOsc i t) (quadOsc j t) w := by
  funext r
  unfold localWave squarePhase foot ridgeWave planeWave quadOsc osc carrier
  simp only [←mul_assoc,←Complex.exp_add]
  congr 2
  push_cast
  ring

theorem ridge_parts (h : RidgeBox b δ f w) (sm : ContDiff ℝ 3 w)
    (u : Control) (i j t : ℝ) :
    (∫ r, localWave (squarePhase f i j) u t w r)=
      ∫ r, ridgeWave f u t (quadInt i t) (quadInt j t) (axisD ex (axisD ey w)) r := by
  have d : ContDiff ℝ 2 (axisD ey w) := axis_smooth sm (by norm_num) _
  have e : ContDiff ℝ 1 (axisD ex (axisD ey w)) := axis_smooth d (by norm_num) _
  have a := ridge_integrable h sm.continuous u t (quad_cont i t) (quad_cont j t)
  have k := ridge_integrable ((h.axis ey).axis ex) e.continuous u t (quad_int_cont i t) (quad_int_cont j t)
  rw [square_wave]
  erw [integral_prod _ a,integral_prod _ k]
  congr 1
  funext s
  simp only [ridgeWave,integral_const_mul,plane_parts_y h sm u s j t (quad_cont i t),
    plane_parts_x (h.axis ey) d u s i t (quad_int_cont j t),neg_neg]
end Dispersion

end
end SlabHeat3D
