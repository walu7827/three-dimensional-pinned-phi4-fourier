import SlabHeat3D.ReducedPhase
import Mathlib.Analysis.Analytic.IsolatedZeros
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Filter

/-- Exact quadratic remainder, including the removable value at zero. -/
def rem2 (f : ℝ → ℝ) := dslope (dslope f 0) 0

theorem analytic_quotient {f : ℝ → ℝ} (h : AnalyticAt ℝ f 0) :
    AnalyticAt ℝ (dslope f 0) 0 := by
  obtain ⟨p,hp⟩ := h
  exact ⟨_,hp.has_fpower_series_dslope_fslope⟩

theorem smooth_rem2 {f : ℝ → ℝ} (h : AnalyticAt ℝ f 0) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (rem2 f) 0 :=
  (analytic_quotient (analytic_quotient h)).contDiffAt

theorem rem2_exact (f : ℝ → ℝ) (x : ℝ) :
    x^2*rem2 f x=f x-f 0-x*deriv f 0 := by
  have e := sub_smul_dslope f 0 x
  have g := sub_smul_dslope (dslope f 0) 0 x
  simp only [sub_zero,smul_eq_mul,dslope_same] at e g
  unfold rem2
  linear_combination e+x*g

theorem rem2_center {f : ℝ → ℝ} (h : AnalyticAt ℝ f 0) :
    2*rem2 f 0=deriv (deriv f) 0 := by
  let g := dslope f 0
  have hg : ContDiffAt ℝ 2 g 0 := (analytic_quotient h).contDiffAt
  have hd : ContDiffAt ℝ 1 (deriv g) 0 := hg.derivWithin (by norm_num)
  have e : f=fun x => f 0+x*g x := by
    funext x
    have l := sub_smul_dslope f 0 x
    simp only [sub_zero,smul_eq_mul] at l
    unfold g
    linarith only [l]
  have eq : deriv f =ᶠ[𝓝 (0:ℝ)] fun x => g x+x*deriv g x := by
    filter_upwards [hg.eventually (by norm_num)] with x hx
    have d := (hx.differentiableAt (by norm_num)).hasDerivAt
    conv_lhs => rw [e]
    simpa using (((hasDerivAt_id' x).mul d).const_add (f 0)).deriv
  rw [eq.deriv_eq,rem2,dslope_same]
  have g' := (hg.differentiableAt (by norm_num)).hasDerivAt
  have g'' := (hd.differentiableAt (by norm_num)).hasDerivAt
  change 2*deriv g 0=_
  exact (by ring : 2*deriv g 0=deriv g 0+(1*deriv g 0+0*deriv (deriv g) 0)).trans
    (g'.add ((hasDerivAt_id' 0).mul g'')).deriv.symm

theorem trig_remainders :
    2*rem2 Real.cos 0 = -1 ∧ 2*rem2 Real.sin 0=0 := by
  have e : deriv Real.cos=fun x => -Real.sin x := funext fun _ => Real.deriv_cos
  rw [rem2_center Real.analyticAt_cos,rem2_center Real.analyticAt_sin,e,Real.deriv_sin]
  simp [Real.deriv_cos,Real.deriv_sin]

end Dispersion

end
end SlabHeat3D
