import SlabHeat3D.GrowingCutoff
namespace SlabHeat3D
open Finset MeasureTheory Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Topology NNReal ComplexConjugate
open Filter Asymptotics

theorem cutoff_geometric_bound :
    ∀ᶠ n : ℕ in atTop,windowRatio^windowCount n≤2*Real.log n := by
  filter_upwards [natural_log_top.eventually (eventually_ge_atTop 1)] with n h
  apply (window_count_power n).trans
  unfold windowRatio
  linarith

theorem cutoff_log_log :
    (fun n : ℕ => (windowCount n:ℝ)+1) =O[atTop] (fun n => Real.log (Real.log n)) := by
  have p := Real.log_pos window_ratio_gt
  apply isBigO_iff.mpr
  refine ⟨(Real.log 2+1+Real.log windowRatio)/Real.log windowRatio,?_⟩
  filter_upwards [cutoff_geometric_bound,natural_log_top.eventually (eventually_gt_atTop 0),
    (Real.tendsto_log_atTop.comp natural_log_top).eventually (eventually_ge_atTop 1)]
    with n h l ll
  change 1≤Real.log (Real.log n) at ll
  have e := Real.log_le_log (pow_pos window_ratio_pos _) h
  rw [Real.log_pow,Real.log_mul (by norm_num) (ne_of_gt l)] at e
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤(windowCount n:ℝ)+1),
    Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans ll),div_mul_eq_mul_div,le_div_iff₀ p]
  nlinarith [Real.log_nonneg (by norm_num : (1:ℝ)≤2)]

/-- The same polynomial versus geometric limit pays both the local
per-layer constants and the last layer selected by minimality. -/
theorem window_polynomial_small (d : ℕ) (L : ℝ) {δ : ℝ} (hp : 0<δ) :
    ∀ᶠ i : ℕ in atTop,L*((i:ℝ)+3)^d≤δ*windowRatio^i := by
  have p := window_ratio_pos
  have t := ((tendsto_pow_const_div_const_pow_of_one_lt d window_ratio_gt).comp
    (tendsto_add_atTop_nat 3)).const_mul (L*windowRatio^3)
  rw [mul_zero] at t
  filter_upwards [t.eventually (gt_mem_nhds hp)] with i h
  change L*windowRatio^3*(((i+3:ℕ):ℝ)^d/windowRatio^(i+3))<δ at h
  rw [pow_add,←mul_div_assoc,div_lt_iff₀ (by positivity)] at h
  push_cast at h
  exact le_of_mul_le_mul_right (by linarith only [h]) (pow_pos p 3)

theorem cutoff_polynomial_small (d : ℕ) (L : ℝ) {δ : ℝ} (hp : 0<δ) :
    ∀ᶠ n : ℕ in atTop,L*((windowCount n:ℝ)+3)^d≤δ*Real.log n := by
  filter_upwards [window_count_top.eventually (window_polynomial_small d L (half_pos hp)),
    cutoff_geometric_bound] with n h le
  exact h.trans ((mul_le_mul_of_nonneg_left le (half_pos hp).le).trans_eq (by ring))

theorem cutoff_little_o (d : ℕ) (L : ℝ) :
    (fun n : ℕ => L*((windowCount n:ℝ)+3)^d) =o[atTop] (fun n => Real.log n) := by
  apply isLittleO_iff.mpr
  intro δ hp
  filter_upwards [cutoff_polynomial_small d |L| hp] with n h
  simp only [Real.norm_eq_abs,abs_mul,abs_pow,
    abs_of_nonneg (by positivity : 0≤(windowCount n:ℝ)+3)]
  exact h.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hp.le)

end
end SlabHeat3D
