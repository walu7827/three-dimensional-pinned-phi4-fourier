import SlabHeat3D.FrozenWeight
import SlabHeat3D.FourIntervals
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Set

variable {t r M D A B : ℝ} {f : ℝ → ℝ} {w : ℝ → ℂ}

theorem frozen_integral_identity (h : StationaryLine f r M D) (a : LineAmplitude w r A B)
    {l u : ℝ} (hl : l≤u) (sub : Icc l u ⊆ Icc (-r) r) (t : ℝ) :
    (∫ x in l..u, frozenError t f w x)=
      (∫ x in l..u, osc t f x*w x)-
      (∫ x in l..u, osc t (parabola (deriv (deriv f) 0)) x)*(osc t f 0*w 0) := by
  have p : ContinuousOn (fun x => osc t f x*w x) [[l,u]] := by
    rw [uIcc_of_le hl]
    exact ((osc_cont h.smooth t).mono sub).mul
      (fun x hx => (a.smooth _ (sub hx)).continuousAt.continuousWithinAt)
  have q : ContinuousOn (osc t (parabola (deriv (deriv f) 0))) [[l,u]] := by
    rw [uIcc_of_le hl]
    exact osc_cont (fun x _ => parabola_smooth _ x) t
  unfold frozenError
  rw [intervalIntegral.integral_sub p.intervalIntegrable (q.intervalIntegrable.mul_const _),
    intervalIntegral.integral_mul_const]

private theorem tail_scale {d x : ℝ} (ht : 0<t) (hd : 0<d) (cube : t*d^3=1)
    (hx : d≤M*|x|) : 1≤t*(M*d^2)*|x| := by
  linarith only [cube,mul_le_mul_of_nonneg_left hx (by positivity : 0≤t*d^2)]

theorem frozen_tail (ht : 0<t) (hr : 0≤r) (hm : 0<M) (hb : 0≤B)
    (h : StationaryLine f r M D) (a : LineAmplitude w r A B)
    {l u : ℝ} (hl : l≤u) (sub : Icc l u ⊆ Icc (-r) r)
    (far : ∀ x ∈ Icc l u, coreRadius t≤|x|) :
    ‖∫ x in l..u, frozenError t f w x‖≤4*(M*(coreRadius t)^2)*(2*A+2*r*B) := by
  let H := deriv (deriv f) 0
  have z : (0:ℝ) ∈ Icc (-r) r := ⟨neg_nonpos.mpr hr,hr⟩
  have nz (x) (hx : x ∈ Icc (-r) r) : deriv (deriv f) x≠0 := by
    intro eq
    have k := h.second _ hx
    norm_num [eq] at k
  have d := (core_scale ht).1
  have q := weighted_first hl ht (fun x hx => h.smooth _ (sub hx))
    (fun x hx => tail_scale ht d (core_cube ht)
      ((far x hx).trans (stationary_slope h (abs_le.mpr (sub hx))).1))
    (fun x hx => nz _ (sub hx)) (fun x hx => a.smooth _ (sub hx))
  have p : ‖∫ x in l..u, osc t (parabola H) x‖≤4*(M*(coreRadius t)^2) := by
    apply first_oscillation hl ht (fun x _ => parabola_smooth H x)
    · intro x hx
      rw [parabola_deriv]
      apply tail_scale ht d (core_cube ht)
      rw [abs_mul]
      have v : 1≤M*|H| := h.second 0 z
      linarith only [far x hx,mul_le_mul_of_nonneg_right v (abs_nonneg x)]
    · intro x _
      rw [parabola_second]
      exact nz 0 z
  have budget := line_budget_bound hl (a.size u (sub (right_mem_Icc.mpr hl)))
    (fun x hx => a.slope x (sub hx))
  have len : u-l≤2*r := by
    linarith only [(sub (left_mem_Icc.mpr hl)).1,(sub (right_mem_Icc.mpr hl)).2]
  have b : lineBudget l u w≤A+2*r*B := by
    linarith only [budget,mul_le_mul_of_nonneg_right len hb]
  rw [frozen_integral_identity h a hl sub]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_mul,osc_unit,one_mul]
  have pos : 0≤4*(M*(coreRadius t)^2) := by positivity
  have v := mul_le_mul p (a.size 0 z) (norm_nonneg _) pos
  unfold H at v
  linarith only [v,q,mul_le_mul_of_nonneg_left b pos]

end Dispersion

end
end SlabHeat3D
