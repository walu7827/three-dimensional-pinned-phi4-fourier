import SlabHeat3D.RidgeChart
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion
open Set Filter

def quadOsc (i t : ℝ) := osc t (fun x => i*x^2)
def quadInt (i t x : ℝ) := ∫ y in (-1:ℝ)..x, quadOsc i t y

theorem quad_cont (i t : ℝ) : Continuous (quadOsc i t) := by unfold quadOsc osc; fun_prop

theorem quad_deriv (i t x : ℝ) : HasDerivAt (quadInt i t) (quadOsc i t x) x :=
  intervalIntegral.integral_hasDerivAt_right ((quad_cont i t).intervalIntegrable _ _)
    ((quad_cont i t).stronglyMeasurable.stronglyMeasurableAtFilter) (quad_cont i t).continuousAt

theorem quad_int_cont (i t : ℝ) : Continuous (quadInt i t) :=
  continuous_iff_continuousAt.mpr fun x => (quad_deriv i t x).continuousAt

theorem quad_bound {i t x : ℝ} (hi : i^2=1) (ht : 0<t) (hx : |x|≤1) :
    ‖quadInt i t x‖≤12*t^(-((1:ℝ)/2)) := by
  have k : 1≤|2*i| := by
    rcases sq_eq_one_iff.mp hi with rfl|rfl <;> norm_num
  have a := (quadratic_primitive (a := -1) (b := 1) ht k).2 x (abs_le.mp hx)
  rw [show oscRate 2 1 t=12*t^(-((1:ℝ)/2)) by norm_num [oscRate,oscCost] ] at a
  exact a

theorem square_parts (i t : ℝ) {w d : ℝ → ℂ} (der : ∀ x, HasDerivAt w (d x) x)
    (c : Continuous d) (out : ∀ x, 1≤|x| → w x=0 ∧ d x=0) :
    (∫ x, quadOsc i t x*w x)= -(∫ x, quadInt i t x*d x) := by
  rw [restrict_line zero_le_one (by intro x hx; rw [(out x hx.le).1,mul_zero]),
      restrict_line zero_le_one (f := fun x => quadInt i t x*d x)
        (by intro x hx; dsimp only; rw [(out x hx.le).2,mul_zero])]
  have k := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -1) (b := 1)
    (u := w) (u' := d) (v := quadInt i t) (v' := quadOsc i t)
    (fun x _ => der x) (fun x _ => quad_deriv i t x)
    (c.intervalIntegrable _ _) ((quad_cont i t).intervalIntegrable _ _)
  rw [(out 1 (by norm_num)).1,(out (-1) (by norm_num)).1,zero_mul,zero_mul,sub_zero,zero_sub] at k
  simp_rw [mul_comm (quadOsc i t _),mul_comm (quadInt i t _)]
  exact k

theorem unit_line_bound {f : ℝ → ℂ} {B : ℝ} (out : ∀ x, 1 < |x| → f x=0)
    (bound : ∀ x, |x|≤1 → ‖f x‖≤B) : ‖∫ x, f x‖≤2*B := by
  rw [restrict_line zero_le_one out]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := B) (by
    rw [Set.uIoc_of_le (by norm_num : (-1:ℝ)≤1)]
    exact fun x hx => bound x (abs_le.mpr (Ioc_subset_Icc_self hx)))).trans
  norm_num
  exact le_of_eq (mul_comm _ _)
end Dispersion

end
end SlabHeat3D
