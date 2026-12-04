import SlabHeat3D.FixedBoxType
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Set Filter intervalIntegral

/-- The sign agrees with the scaled inner integral. -/
def osc (t : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℂ := Complex.exp (((-t*f x : ℝ):ℂ)*Complex.I)

theorem osc_unit (t : ℝ) (f : ℝ → ℝ) (x : ℝ) : ‖osc t f x‖=1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem osc_deriv {f : ℝ → ℝ} {x : ℝ} (h : ContDiffAt ℝ ⊤ f x) (t : ℝ) :
    HasDerivAt (osc t f) (osc t f x*(((-t*deriv f x : ℝ):ℂ)*Complex.I)) x :=
  ((((h.differentiableAt (by simp)).hasDerivAt.const_mul (-t)).ofReal_comp).mul_const
    Complex.I).cexp

theorem osc_cont {f : ℝ → ℝ} {a b : ℝ} (h : ∀ x ∈ Icc a b, ContDiffAt ℝ ⊤ f x) (t : ℝ) :
    ContinuousOn (osc t f) (Icc a b) :=
  fun x hx => (osc_deriv (h x hx) t).continuousAt.continuousWithinAt

theorem parts_bound {a b K : ℝ} (hab : a≤b) {u v U V : ℝ → ℂ}
    (hu : ∀ x ∈ Icc a b, HasDerivAt u (U x) x)
    (hv : ∀ x ∈ Icc a b, HasDerivAt v (V x) x)
    (cu : ContinuousOn U (Icc a b)) (cv : ContinuousOn V (Icc a b))
    (k : ∀ x ∈ Icc a b, ‖v x‖≤K) :
    ‖∫ x in a..b, u x*V x‖≤‖u b‖*‖v b‖+‖u a‖*‖v a‖+
      (∫ x in a..b, ‖U x‖)*K := by
  have c : ContinuousOn v (Icc a b) :=
    fun x hx => (hv x hx).continuousAt.continuousWithinAt
  have eq := integral_mul_deriv_eq_deriv_mul (a := a) (b := b)
    (u := u) (v := v) (u' := U) (v' := V)
    (by rwa [uIcc_of_le hab]) (by rwa [uIcc_of_le hab])
    ((show ContinuousOn U [[a,b]] by rwa [uIcc_of_le hab]).intervalIntegrable)
    ((show ContinuousOn V [[a,b]] by rwa [uIcc_of_le hab]).intervalIntegrable)
  rw [eq,←intervalIntegral.integral_mul_const]
  apply (norm_sub_le _ _).trans
  refine add_le_add (by simpa only [norm_mul] using norm_sub_le (u b*v b) (u a*v a)) ?_
  apply (intervalIntegral.norm_integral_le_integral_norm hab).trans
  apply intervalIntegral.integral_mono_on hab
  · exact (show ContinuousOn (fun x => ‖U x*v x‖) [[a,b]] by
      rw [uIcc_of_le hab]; exact (cu.mul c).norm).intervalIntegrable
  · exact (show ContinuousOn (fun x => ‖U x‖*K) [[a,b]] by
      rw [uIcc_of_le hab]; exact cu.norm.mul continuousOn_const).intervalIntegrable
  intro x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (k x hx) (norm_nonneg _)

theorem interval_variation {a b : ℝ} (hab : a≤b) {u U : ℝ → ℝ}
    (hu : ∀ x ∈ Icc a b, HasDerivAt u (U x) x)
    (c : ContinuousOn U (Icc a b)) (nz : ∀ x ∈ Icc a b, U x≠0) :
    (∫ x in a..b, |U x|)≤|u b|+|u a| := by
  have eq := integral_eq_sub_of_hasDerivAt (a := a) (b := b) (f := u) (f' := U)
    (by rwa [uIcc_of_le hab]) (show ContinuousOn U [[a,b]] by rwa [uIcc_of_le hab]).intervalIntegrable
  by_cases pos : ∀ x ∈ Icc a b, 0≤U x
  · have e : EqOn (fun x => |U x|) U [[a,b]] := by
      rw [uIcc_of_le hab]
      exact fun x hx => abs_of_nonneg (pos x hx)
    rw [integral_congr e,eq]
    linarith only [le_abs_self (u b),neg_le_abs (u a)]
  push Not at pos
  obtain ⟨x,hx,h⟩ := pos
  have e : EqOn (fun y => |U y|) (fun y => -U y) [[a,b]] := by
    rw [uIcc_of_le hab]
    intro y hy
    apply abs_of_nonpos
    by_contra! v
    obtain ⟨z,hz,g⟩ := isPreconnected_Icc.intermediate_value hx hy c
      (show (0:ℝ) ∈ Icc (U x) (U y) from ⟨h.le,v.le⟩)
    exact nz z hz g
  rw [integral_congr e,intervalIntegral.integral_neg,eq]
  linarith only [neg_le_abs (u b),le_abs_self (u a)]

end Dispersion

end
end SlabHeat3D
