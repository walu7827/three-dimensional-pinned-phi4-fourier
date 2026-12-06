import SlabHeat3D.MovingWindow
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open Set

def middleWeight (y : ℝ) := y*Real.exp (-y)

theorem middle_mass (a b : ℝ) :
    (∫ y in a..b, middleWeight y) =
      (1+a)*Real.exp (-a)-(1+b)*Real.exp (-b) := by
  let F := fun y : ℝ => -((1+y)*Real.exp (-y))
  have d (y : ℝ) : HasDerivAt F (middleWeight y) y := by
    have h := (((hasDerivAt_id' y).const_add 1).mul (hasDerivAt_id' y).neg.exp).neg
    convert h using 1
    simp only [middleWeight,Pi.neg_apply]
    ring
  have c : Continuous middleWeight := by unfold middleWeight; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F)
    (fun y _ => d y) (c.intervalIntegrable _ _)]
  unfold F
  ring

theorem middle_mass_le {a b : ℝ} (hb : 0≤b) : (∫ y in a..b, middleWeight y)≤1 := by
  rw [middle_mass]
  apply (sub_le_self _ (by positivity)).trans
  rw [Real.exp_neg,←div_eq_mul_inv,div_le_one (Real.exp_pos _),add_comm]
  exact Real.add_one_le_exp _

theorem middle_control {a b C z : ℝ} (ha : 0<a) (hab : a≤b) (hz : 0<z) (hc : 0≤C)
    {f : ℝ → ℂ} (m : Measurable f) (p : ∀ t : ℝ, 0<t → ‖f t‖≤C) :
    IntervalIntegrable (fun y => (middleWeight y:ℂ)*f (y/z)) volume a b ∧
    ‖∫ y in a..b, (middleWeight y:ℂ)*f (y/z)‖≤C := by
  have c : Continuous middleWeight := by unfold middleWeight; fun_prop
  have h := interval_control hab (f := fun y => (middleWeight y:ℂ)*f (y/z))
    (by have := c.measurable; fun_prop) (c.mul (continuous_const (y := C))) (by
      intro y hy
      have q := ha.trans_le hy.1
      have k : 0≤middleWeight y := by unfold middleWeight; positivity
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg k]
      exact mul_le_mul_of_nonneg_left (p _ (div_pos q hz)) k)
  refine ⟨h.1,h.2.trans ?_⟩
  change (∫ y in a..b, middleWeight y*C)≤C
  rw [intervalIntegral.integral_mul_const]
  exact mul_le_of_le_one_left hc (middle_mass_le (ha.le.trans hab))


end
end SlabHeat3D
