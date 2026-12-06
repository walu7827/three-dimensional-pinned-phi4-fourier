import SlabHeat3D.QuadraticTail
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Set

/-- Anchor the primitive at the outer endpoint on each side. The amplitude
vanishes at the other endpoint. The term growing like t x² is multiplied
by a tail bounded after multiplication by t |x|. -/
theorem anchored_half {a b z d t H M B D : ℝ} (hab : a≤b)
    (side : (a=0 ∧ b=z) ∨ (a=z ∧ b=0)) (len : b-a≤d)
    (ht : 0<t) (hm : 0<M) (hh : 1≤M*|H|) (hb : 0≤B) (hd : 0≤D)
    {u : ℝ → ℂ} (zero : u 0=0) (sm : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 u x)
    (bound : ∀ x ∈ Icc a b, ‖deriv u x‖≤B+D*t*x^2) :
    ‖∫ x in a..b, u x*osc t (parabola H) x‖≤(B+4*M*D)*d^2 := by
  let w := osc t (parabola H)
  let P := fun x => ∫ y in z..x, w y
  have dp : 0≤d := (sub_nonneg.mpr hab).trans len
  have cw : Continuous w := continuous_iff_continuousAt.mpr
    (fun x => (osc_deriv (parabola_smooth H x) t).continuousAt)
  have p (x) : HasDerivAt P (w x) x := intervalIntegral.integral_hasDerivAt_right
    (cw.intervalIntegrable _ _) cw.stronglyMeasurable.stronglyMeasurableAtFilter cw.continuousAt
  have cu : ContinuousOn (deriv u) (Icc a b) := fun x hx =>
    ((sm x hx).derivWithin (m := 0) (by simp)).continuousAt.continuousWithinAt
  have eq := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := a) (b := b)
    (u := u) (u' := deriv u) (v := P) (v' := w)
    (by rw [uIcc_of_le hab]; exact fun x hx => ((sm x hx).differentiableAt (by simp)).hasDerivAt)
    (fun x _ => p x) (by apply ContinuousOn.intervalIntegrable; rwa [uIcc_of_le hab])
    (cw.intervalIntegrable _ _)
  have pz : P z=0 := intervalIntegral.integral_same
  have edge : u b*P b-u a*P a=0 := by
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [zero,pz]
  rw [edge,zero_sub] at eq
  change ‖∫ x in a..b, u x*w x‖≤_
  rw [eq,norm_neg]
  have k (x) (hx : x ∈ Icc a b) : ‖deriv u x*P x‖≤(B+4*M*D)*d := by
    have l : (0≤x ∧ x≤z) ∨ (z≤x ∧ x≤0) := by
      rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Or.inl hx
      · exact Or.inr hx
    have sx : |x|≤d := by rw [abs_le]; rcases side with q|q <;> constructor <;> linarith [hx.1,hx.2]
    have sz : |x-z|≤d := by rw [abs_le]; rcases side with q|q <;> constructor <;> linarith [hx.1,hx.2]
    have small : ‖P x‖≤d :=
      (intervalIntegral.norm_integral_le_of_norm_le_const (f := w) (a := z) (b := x)
        (fun y _ => (osc_unit t (parabola H) y).le)).trans (by simpa using sz)
    have far : t*|x| * ‖P x‖≤4*M := quadratic_tail ht hm hh l
    have q := mul_le_mul_of_nonneg_right far (mul_nonneg hd (abs_nonneg x))
    have r : D*t*x^2*‖P x‖≤4*M*D*d := by
      rw [←sq_abs x]
      linarith only [q,mul_le_mul_of_nonneg_left sx (by positivity : 0≤4*M*D)]
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (bound x hx) (norm_nonneg _)).trans
      (by linarith only [r,mul_le_mul_of_nonneg_left small hb])
  have v := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
    (f := fun x => deriv u x*P x) (C := (B+4*M*D)*d)
    (by rw [uIoc_of_le hab]; exact fun x hx => k x (Ioc_subset_Icc_self hx))
  rw [abs_of_nonneg (sub_nonneg.mpr hab)] at v
  exact v.trans (by rw [pow_two,←mul_assoc]; gcongr)

end Dispersion

end
end SlabHeat3D
