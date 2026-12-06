import SlabHeat3D.AnchoredParts
import SlabHeat3D.StationarySlope
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Set

def phaseError (f : ℝ → ℝ) (x : ℝ) := f x-parabola (deriv (deriv f) 0) x

def frozenError (t : ℝ) (f : ℝ → ℝ) (w : ℝ → ℂ) (x : ℝ) :=
  osc t f x*w x-osc t (parabola (deriv (deriv f) 0)) x*(osc t f 0*w 0)

def frozenWeight (t : ℝ) (f : ℝ → ℝ) (w : ℝ → ℂ) (x : ℝ) :=
  osc t (phaseError f) x*w x-osc t f 0*w 0

theorem frozen_zero (t : ℝ) (f : ℝ → ℝ) (w : ℝ → ℂ) : frozenWeight t f w 0=0 := by
  simp [frozenWeight,osc,phaseError,parabola]

theorem frozen_factor (t : ℝ) (f : ℝ → ℝ) (w : ℝ → ℂ) (x : ℝ) :
    frozenError t f w x=frozenWeight t f w x*osc t (parabola (deriv (deriv f) 0)) x := by
  have e : osc t (phaseError f) x*osc t (parabola (deriv (deriv f) 0)) x=osc t f x := by
    unfold osc phaseError
    rw [←Complex.exp_add]
    congr 1
    push_cast
    ring
  unfold frozenError frozenWeight
  rw [←e]
  ring

structure LineAmplitude (w : ℝ → ℂ) (r A B : ℝ) : Prop where
  smooth : ∀ x ∈ Icc (-r) r, ContDiffAt ℝ 1 w x
  size : ∀ x ∈ Icc (-r) r, ‖w x‖≤A
  slope : ∀ x ∈ Icc (-r) r, ‖deriv w x‖≤B

theorem frozen_weight_bound {t r M D A B : ℝ} {f : ℝ → ℝ} {w : ℝ → ℂ}
    (ht : 0<t) (ha : 0≤A) (h : StationaryLine f r M D) (a : LineAmplitude w r A B)
    (x : ℝ) (hx : x ∈ Icc (-r) r) :
    ContDiffAt ℝ 1 (frozenWeight t f w) x ∧
    ‖deriv (frozenWeight t f w) x‖≤B+(A*D)*t*x^2 := by
  have q := parabola_smooth (deriv (deriv f) 0) x
  have g : ContDiffAt ℝ ⊤ (phaseError f) x := (h.smooth x hx).sub q
  have k := (stationary_slope h (abs_le.mpr hx)).2
  have l : |deriv (phaseError f) x|≤D*x^2 := by
    have e := (((h.smooth x hx).differentiableAt (by simp)).hasDerivAt.sub
      (q.differentiableAt (by simp)).hasDerivAt).deriv
    rw [parabola_deriv] at e
    change |deriv (f-parabola (deriv (deriv f) 0)) x|≤_
    rwa [e]
  constructor
  · have c : ContDiffAt ℝ 1 (osc t (phaseError f)) x := by
      have v := g.of_le (show (1 : WithTop ℕ∞)≤⊤ from le_top)
      have u : ContDiffAt ℝ 1 (fun y => -t*phaseError f y) x := contDiffAt_const.mul v
      exact (((Complex.ofRealCLM.contDiff.contDiffAt).comp x u).mul contDiffAt_const).cexp
    exact (c.mul (a.smooth x hx)).sub contDiffAt_const
  · have e := (((osc_deriv g t).mul ((a.smooth x hx).differentiableAt
      (by simp)).hasDerivAt).sub_const (osc t f 0*w 0)).deriv
    change ‖deriv (fun y => (osc t (phaseError f)*w) y-osc t f 0*w 0) x‖≤_
    rw [e]
    apply (norm_add_le _ _).trans
    simp only [norm_mul,osc_unit,norm_I,norm_real,Real.norm_eq_abs,abs_neg,
      abs_of_pos ht,one_mul,mul_one]
    have u := mul_le_mul_of_nonneg_left l ht.le
    have v := mul_le_mul_of_nonneg_left (a.size x hx) (mul_nonneg ht.le (abs_nonneg (deriv (phaseError f) x)))
    linarith only [v,mul_le_mul_of_nonneg_right u ha,a.slope x hx]

end Dispersion

end
end SlabHeat3D
