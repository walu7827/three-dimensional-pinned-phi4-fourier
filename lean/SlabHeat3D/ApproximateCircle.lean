import SlabHeat3D.FiveDerivatives
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

/-- A single real angle along a curve. The residual is the actual
component of the phase gradient, with the positive frequency W. -/
def componentError (θ W : ℝ → ℝ) (v t : ℝ) := Real.sin (θ t)/W t-v

variable {θ W E : ℝ → ℝ} {v : ℝ}

theorem component_smooth (a : ContDiffAt ℝ ⊤ θ 0) (b : ContDiffAt ℝ ⊤ W 0)
    (p : W 0≠0) (v : ℝ) : ContDiffAt ℝ ⊤ (componentError θ W v) 0 :=
  (a.sin.div b p).sub contDiffAt_const

theorem component_circle (a : ContDiffAt ℝ ⊤ θ 0) (b : ContDiffAt ℝ ⊤ W 0)
    (c : ContDiffAt ℝ ⊤ E 0) (p : ∀ t, W t≠0) (sq : ∀ t, W t^2=E t)
    (h : FlatFive (componentError θ W v)) :
    CircleJet (atZero (fun t => Real.cos (θ t))) (atZero E) (v^2) := by
  have d := h.mul (component_smooth a b (p 0) v)
    (b.neg.mul (a.sin.add ((contDiffAt_const (c := v)).mul b)))
  apply circle_derivatives a.cos c
  apply d.congr
  filter_upwards with t
  dsimp only [componentError]
  rw [←sq]
  have nz := p t
  field_simp
  linear_combination Real.sin_sq_add_cos_sq (θ t)

theorem component_tangent (a : ContDiffAt ℝ ⊤ θ 0) (b : ContDiffAt ℝ ⊤ W 0)
    (p : W 0≠0) (sq : ∀ t, W t^2=E t) (h : FlatFive (componentError θ W v))
    (e : atZero E 1=0) (k : atZero (fun t => Real.cos (θ t)) 1=0) :
    deriv θ 0=0 := by
  have i := (a.differentiableAt (by simp)).hasDerivAt
  have j := (b.differentiableAt (by simp)).hasDerivAt
  have w : deriv W 0=0 := by
    have q := (j.pow 2).deriv
    rw [show W^2=E from funext sq] at q
    rw [atZero,iteratedDeriv_one] at e
    norm_num [e] at q
    exact q.resolve_left p
  have y := h 1 (by decide)
  unfold componentError at y
  rw [atZero,iteratedDeriv_one] at y
  have d := ((i.sin.div j p).sub_const v).deriv
  erw [d,w,mul_zero,sub_zero,div_eq_zero_iff] at y
  have l := (mul_eq_zero.mp (y.resolve_right (pow_ne_zero _ p))).resolve_right p
  rw [atZero,iteratedDeriv_one,i.cos.deriv] at k
  by_contra ne
  have co := (mul_eq_zero.mp l).resolve_right ne
  have si : Real.sin (θ 0)=0 := by
    apply mul_right_cancel₀ ne
    linarith only [k]
  have t := Real.sin_sq_add_cos_sq (θ 0)
  norm_num [co,si] at t

end Dispersion

end
end SlabHeat3D
