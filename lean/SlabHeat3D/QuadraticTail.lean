import SlabHeat3D.SplitOscillation
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Set Filter

def parabola (H x : ℝ) := H/2*x^2

theorem parabola_deriv (H : ℝ) : deriv (parabola H)=fun x => H*x := by
  funext x
  have k := (((hasDerivAt_id' x).pow 2).const_mul (H/2)).deriv
  change deriv (fun y : ℝ => H/2*y^2) x=_
  refine k.trans ?_
  norm_num
  ring

theorem parabola_second (H x : ℝ) : deriv (deriv (parabola H)) x=H := by
  rw [parabola_deriv,((hasDerivAt_id' x).const_mul H).deriv,mul_one]

theorem parabola_smooth (H x : ℝ) : ContDiffAt ℝ ⊤ (parabola H) x := by
  unfold parabola
  fun_prop

/-- Tail control without dividing by the distance to the stationary point
in the conclusion. This includes x = 0. -/
theorem quadratic_tail {t M H x z : ℝ} (ht : 0<t) (hm : 0<M) (hh : 1≤M*|H|)
    (side : (0≤x ∧ x≤z) ∨ (z≤x ∧ x≤0)) :
    t*|x| * ‖∫ y in z..x, osc t (parabola H) y‖≤4*M := by
  by_cases hx : x=0
  · subst x
    simp only [abs_zero,mul_zero,zero_mul]
    positivity
  have p := abs_pos.mpr hx
  have hn : H≠0 := by intro eq; norm_num [eq] at hh
  have k {a b : ℝ} (h : a≤b) (g : ∀ y ∈ Icc a b, |x|≤|y|) :
      t*|x| * ‖∫ y in a..b, osc t (parabola H) y‖≤4*M := by
    have l (y) (hy : y ∈ Icc a b) :
        1≤t*(M/(t*|x|))*|deriv (parabola H) y| := by
      rw [parabola_deriv,abs_mul]
      have q : 1≤t*(M/(t*|x|))*(|H| * |x|) := by
        rw [show t*(M/(t*|x|))*(|H| * |x|)=M*|H| by field_simp]
        exact hh
      exact q.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (g y hy) (abs_nonneg _)) (by positivity))
    have v := first_oscillation h ht (fun y _ => parabola_smooth H y) l
      (fun y _ => by rw [parabola_second]; exact hn)
    exact (mul_le_mul_of_nonneg_left v (mul_pos ht p).le).trans (le_of_eq (by field_simp))
  rcases side with h|h
  · rw [intervalIntegral.integral_symm,norm_neg]
    apply k h.2
    intro y hy
    exact (abs_of_nonneg h.1).le.trans (hy.1.trans (le_abs_self _))
  · apply k h.1
    intro y hy
    rw [abs_of_nonpos h.2]
    exact (neg_le_neg hy.2).trans (neg_le_abs _)

end Dispersion

end
end SlabHeat3D
