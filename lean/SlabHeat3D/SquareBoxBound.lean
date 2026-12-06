import SlabHeat3D.PlaneParts
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion
open Set

theorem unit_plane_bound {F : Direction → ℂ} {B : ℝ} (h : Integrable F)
    (out : ∀ x y, ¬(|x|≤1 ∧ |y|≤1) → F (x,y)=0)
    (bound : ∀ x y, |x|≤1 → |y|≤1 → ‖F (x,y)‖≤B) :
    ‖∫ p, F p‖≤2*(2*B) := by
  erw [integral_prod _ h]
  apply unit_line_bound
  · intro x hx
    simp only [fun y => out x y (fun k => hx.not_ge k.1),integral_zero]
  intro x hx
  exact unit_line_bound (fun y hy => out x y (fun k => hy.not_ge k.2)) (bound x · hx)

theorem square_box_bound {b : Control} {δ : ℝ} {f : LinePoint → ℝ} {w : AngularPoint → ℂ}
    (h : RidgeBox b δ f w) (sm : Continuous w)
    {u : Control} {i j t A : ℝ} (hi : i^2=1) (hj : j^2=1) (ht : 0<t)
    (line : ∀ x : Direction, ‖∫ s : ℝ, carrier t (f (u,s))*w (u,s,x)‖≤A) :
    ‖∫ r, ridgeWave f u t (quadInt i t) (quadInt j t) w r‖≤
      2*(2*(12*t^(-((1:ℝ)/2))*(12*t^(-((1:ℝ)/2))*A))) := by
  have a : Integrable (ridgeWave f u t (quadInt i t) (quadInt j t) w)
      ((volume : Measure ℝ).prod (volume : Measure Direction)) :=
    ridge_integrable h sm u t (quad_int_cont i t) (quad_int_cont j t)
  erw [integral_prod_symm _ a]
  apply unit_plane_bound a.integral_prod_right
  · intro x y out
    have zero (s : ℝ) : w (u,s,x,y)=0 := h.out (fun p => out ⟨p.2.2.1.le,p.2.2.2.1.le⟩)
    simp only [ridgeWave,planeWave,zero,mul_zero,integral_zero]
  intro x y hx hy
  simp only [ridgeWave,planeWave,mul_left_comm (carrier t _) (quadInt i t x),
    mul_left_comm (carrier t _) (quadInt j t y),integral_const_mul,norm_mul]
  exact mul_le_mul (quad_bound hi ht hx)
    (mul_le_mul (quad_bound hj ht hy) (line (x,y)) (norm_nonneg _) (by positivity))
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
end Dispersion

end
end SlabHeat3D
