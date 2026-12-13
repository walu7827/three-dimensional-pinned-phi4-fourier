import SlabHeat3D.Crossing233Uniform
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
open scoped NNReal ENNReal Real Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8192

theorem weight_bound233 {x : ℝ} (h : 0<x) : ‖weight233 x‖≤1 := by
  rw [weight233,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),
    Real.exp_neg,←div_eq_mul_inv,div_le_one (Real.exp_pos _)]
  linarith [Real.add_one_le_exp x]

/-- The microscopic endpoints of (227) are on the n scale. The flux
difference is bounded on the whole positive axis. -/
theorem move233 {a b : ℕ → ℝ} {u v : ℝ} (hu : 0<u) (hv : 0<v)
    (ha : Tendsto a atTop (𝓝 u)) (hb : Tendsto b atTop (𝓝 v))
    {F : ℕ → ℝ → ℂ} (h : ∀ᶠ n in atTop, ContinuousOn (F n) (Ioi 0) ∧
      ∀ t : ℝ, 0<t → ‖F n t‖ ≤ 2) :
    Tendsto (fun n => (∫ t in a n..b n,weight233 t*F n t) -
      ∫ t in u..v,weight233 t*F n t) atTop (𝓝 0) := by
  have lim := ((tendsto_const_nhds (x:=u)).sub ha).abs.const_mul 2
  have lim' := ((tendsto_const_nhds (x:=v)).sub hb).abs.const_mul 2
  rw [sub_self,abs_zero,mul_zero] at lim lim'
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (by simpa only [zero_add] using lim.add lim')
  filter_upwards [ha.eventually_const_lt hu,hb.eventually_const_lt hv,h] with n h1 h2 k
  have i {x y : ℝ} (p : 0<x) (q : 0<y) :
      IntervalIntegrable (fun t => weight233 t*F n t) volume x y :=
    (continuous_weight233.continuousOn.mul k.1).mono
      (show uIcc x y ⊆ Ioi 0 from fun _ t =>
        lt_of_lt_of_le (lt_min p q) t.1) |>.intervalIntegrable
  have j {x y : ℝ} (p : 0<x) (q : 0<y) :
      ‖∫ t in x..y,weight233 t*F n t‖ ≤ 2*|y-x| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    have z : 0<t := (lt_min p q).trans ht.1
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (weight_bound233 z)).trans (k.2 t z)
  rw [intervalIntegral.integral_interval_sub_interval_comm (i h1 h2) (i hu hv) (i h1 hu)]
  exact (norm_sub_le _ _).trans (add_le_add (j h1 hu) (j h2 hv))

theorem fixed233 {u v : ℝ} (hu : 0<u) (hv : u≤v) {F : ℕ → ℝ → ℂ} {f : ℝ → ℂ}
    (h : ∀ᶠ n in atTop, ContinuousOn (F n) (Ioi 0) ∧ ∀ t : ℝ, 0<t → ‖F n t‖≤1)
    (l : ∀ t ∈ Ioc u v, Tendsto (fun n => F n t) atTop (𝓝 (f t))) :
    Tendsto (fun n => ∫ t in u..v,weight233 t*F n t) atTop
      (𝓝 (∫ t in u..v,weight233 t*f t)) := by
  simp only [intervalIntegral.integral_of_le hv]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1) ?_ ?_
    (integrable_const _) ?_
  · filter_upwards [h] with n k
    exact ((continuous_weight233.continuousOn.mul k.1).mono
      (show Ioc u v ⊆ Ioi 0 from fun _ ht => hu.trans ht.1)).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [h] with n k
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have z := hu.trans ht.1
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (weight_bound233 z)).trans (k.2 t z)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (l t ht).const_mul _

end
end SlabHeat3D
