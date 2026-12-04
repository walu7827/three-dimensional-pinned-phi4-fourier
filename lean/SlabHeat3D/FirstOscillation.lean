import SlabHeat3D.IntervalParts
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Set Filter

/-- A reciprocal derivative has variation controlled by the two endpoints
when the second derivative never vanishes. No upper derivative bound enters. -/
theorem first_oscillation {a b t d : ℝ} {f : ℝ → ℝ} (hab : a≤b) (ht : 0<t)
    (h : ∀ x ∈ Icc a b, ContDiffAt ℝ ⊤ f x)
    (l : ∀ x ∈ Icc a b, 1≤t*d*|deriv f x|)
    (nz : ∀ x ∈ Icc a b, deriv (deriv f) x≠0) :
    ‖∫ x in a..b, osc t f x‖≤4*d := by
  let g := fun x => -t*deriv f x
  let G := fun x => -t*deriv (deriv f) x
  let u := fun x => (g x)⁻¹
  let U := fun x => -G x/(g x)^2
  let V := fun x => osc t f x*((g x:ℂ)*Complex.I)
  have sm (x) (hx : x ∈ Icc a b) : ContDiffAt ℝ ⊤ (deriv f) x := (h x hx).derivWithin le_top
  have ne (x) (hx : x ∈ Icc a b) : g x≠0 := by
    apply mul_ne_zero (neg_ne_zero.mpr ht.ne')
    intro z
    have q := l x hx
    rw [z,abs_zero,mul_zero] at q
    norm_num at q
  have bound (x) (hx : x ∈ Icc a b) : |u x|≤d := by
    rw [show u x=(g x)⁻¹ from rfl,abs_inv,inv_eq_one_div,div_le_iff₀ (abs_pos.mpr (ne x hx))]
    unfold g
    rw [abs_mul,abs_neg,abs_of_pos ht]
    linarith only [l x hx]
  have gd (x) (hx : x ∈ Icc a b) : HasDerivAt g (G x) x :=
    ((sm x hx).differentiableAt (by simp)).hasDerivAt.const_mul _
  have ud (x) (hx : x ∈ Icc a b) : HasDerivAt u (U x) x :=
    (gd x hx).inv (ne x hx)
  have cu : ContinuousOn U (Icc a b) := by
    intro x hx
    have r : ContDiffAt ℝ ⊤ (deriv (deriv f)) x := (sm x hx).derivWithin le_top
    exact ((continuousAt_const.mul r.continuousAt).neg.div
      ((gd x hx).continuousAt.pow 2) (pow_ne_zero 2 (ne x hx))).continuousWithinAt
  have cv : ContinuousOn V (Icc a b) := fun x hx =>
    ((osc_deriv (h x hx) t).continuousAt.mul
      ((gd x hx).continuousAt.ofReal.mul continuousAt_const)).continuousWithinAt
  have un (x) (hx : x ∈ Icc a b) : U x≠0 :=
    div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (neg_ne_zero.mpr ht.ne') (nz x hx)))
      (pow_ne_zero 2 (ne x hx))
  have var := interval_variation hab ud cu un
  have k := parts_bound (u := fun x => (u x:ℂ)) (U := fun x => (U x:ℂ)) (v := osc t f)
    (V := V) hab (fun x hx => (ud x hx).ofReal_comp) (fun x hx => osc_deriv (h x hx) t)
    (continuous_ofReal.comp_continuousOn cu) cv (fun x _ => (osc_unit t f x).le)
  have eq : EqOn (fun x => (u x:ℂ)*V x) (fun x => osc t f x*Complex.I) [[a,b]] := by
    rw [uIcc_of_le hab]
    intro x hx
    change ((g x)⁻¹:ℝ) * (osc t f x*((g x:ℂ)*Complex.I))=_
    rw [ofReal_inv]
    have n : (g x:ℂ)≠0 := ofReal_ne_zero.mpr (ne x hx)
    field_simp
  rw [intervalIntegral.integral_congr eq,intervalIntegral.integral_mul_const] at k
  simp only [norm_mul,norm_I,mul_one,osc_unit,norm_real,Real.norm_eq_abs] at k
  linarith only [k,var,bound a (left_mem_Icc.mpr hab),bound b (right_mem_Icc.mpr hab)]

end Dispersion

end
end SlabHeat3D
