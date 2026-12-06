import SlabHeat3D.IntervalParts
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Set Filter

def lineBudget (a b : ℝ) (w : ℝ → ℂ) := ‖w b‖+∫ x in a..b, ‖deriv w x‖

theorem line_budget_nonneg {a b : ℝ} (hab : a≤b) (w : ℝ → ℂ) : 0≤lineBudget a b w :=
  add_nonneg (norm_nonneg _) (intervalIntegral.integral_nonneg hab (fun _ _ => norm_nonneg _))

theorem osc_primitive_deriv {a b : ℝ} {f : ℝ → ℝ}
    (h : ∀ x ∈ Icc a b, ContDiffAt ℝ ⊤ f x) (t : ℝ) {y : ℝ} (hy : y ∈ Icc a b) :
    HasDerivAt (fun z => ∫ x in a..z, osc t f x) (osc t f y) y := by
  have c : ContinuousOn (osc t f) [[a,y]] := by
    rw [uIcc_of_le hy.1]
    exact (osc_cont h t).mono (Icc_subset_Icc le_rfl hy.2)
  obtain ⟨V,sub,op,mem⟩ := mem_nhds_iff.mp ((h y hy).eventually (by simp))
  refine intervalIntegral.integral_hasDerivAt_right c.intervalIntegrable ?_
    (osc_deriv (h y hy) t).continuousAt
  exact ContinuousAt.stronglyMeasurableAtFilter op
    (fun x hx => (osc_deriv (sub hx) t).continuousAt) y mem

/-- The primitive starts at a. The surviving boundary term is the value
of the complex amplitude at b. -/
theorem weight_primitive {a b t K : ℝ} {f : ℝ → ℝ} {w : ℝ → ℂ} (hab : a≤b)
    (h : ∀ x ∈ Icc a b, ContDiffAt ℝ ⊤ f x)
    (hw : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 w x)
    (bound : ∀ y ∈ Icc a b, ‖∫ x in a..y, osc t f x‖≤K) :
    ‖∫ x in a..b, osc t f x*w x‖≤K*lineBudget a b w := by
  let v := fun y => ∫ x in a..y, osc t f x
  have cu : ContinuousOn (deriv w) (Icc a b) := fun x hx =>
    ((hw x hx).derivWithin (m := 0) (by simp)).continuousAt.continuousWithinAt
  have q := parts_bound (u := w) (v := v) (U := deriv w) (V := osc t f) hab
    (fun x hx => ((hw x hx).differentiableAt (by simp)).hasDerivAt)
    (fun _ => osc_primitive_deriv h t) cu (osc_cont h t) bound
  have z : v a=0 := intervalIntegral.integral_same
  rw [z,norm_zero,mul_zero,add_zero] at q
  have eq : (fun x => osc t f x*w x)=fun x => w x*osc t f x := by funext x; ring
  rw [eq]
  refine q.trans ?_
  unfold lineBudget
  have k : ‖v b‖≤K := bound b (right_mem_Icc.mpr hab)
  linarith only [mul_le_mul_of_nonneg_left k (norm_nonneg (w b))]

theorem line_budget_bound {a b A B : ℝ} {w : ℝ → ℂ} (hab : a≤b)
    (hw : ‖w b‖≤A) (hd : ∀ x ∈ Icc a b, ‖deriv w x‖≤B) :
    lineBudget a b w≤A+(b-a)*B := by
  apply add_le_add hw
  have q := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
    (f := fun x => ‖deriv w x‖) (C := B) (by
      rw [uIoc_of_le hab]
      intro x hx
      simpa using hd x (Ioc_subset_Icc_self hx))
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hab),mul_comm B] at q
  exact (le_abs_self _).trans q

end Dispersion

end
end SlabHeat3D
