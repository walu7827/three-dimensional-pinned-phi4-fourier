import SlabHeat3D.Return42Window
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
open PacketTopology ProbabilityTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {n M : ℕ} [NeZero M]
set_option synthInstance.maxSize 8192

theorem rate42_limit {e : ℕ → ℝ} (h : Tendsto e atTop (𝓝 0)) (η R : ℝ) :
    Tendsto (fun n => rate42 n (e n) (η/n) R) atTop (𝓝 (Real.sqrt R)⁻¹) := by
  have n : Tendsto (fun k : ℕ => (k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have a : Tendsto (fun k : ℕ => 1/((k:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (n.atTop_add (tendsto_const_nhds (x:=(1:ℝ))))
  have b : Tendsto (fun k : ℕ => η/(k:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop n
  simpa only [rate42,Real.sqrt_zero,abs_zero,add_zero,mul_zero] using
    (((tendsto_const_nhds (x:=(Real.sqrt R)⁻¹)).add h.sqrt).add
      (((h.add a.sqrt).add b.abs).const_mul R))

/-- First take the board limit with R fixed. Its remaining upper bound
is C / sqrt R, which tends to zero as the averaging window grows. -/
theorem fixed42_limit {e : ℕ → ℝ} (h : Tendsto e atTop (𝓝 0)) {L : ℝ} (hl : 0<L)
    (C η : ℝ) {f : ℕ → ℂ} (b : ∀ᶠ n : ℕ in atTop,∀ R,1≤R → R≤L*n →
      ‖f n‖≤C*rate42 n (e n) (η/n) R) : Tendsto f atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro r hr
  have l : Tendsto (fun R => C*(Real.sqrt R)⁻¹) atTop (𝓝 0) := by
    simpa using Real.tendsto_sqrt_atTop.inv_tendsto_atTop.const_mul C
  obtain ⟨R,hr₁,hr₂⟩ := ((eventually_ge_atTop (1:ℝ)).and (l.eventually_lt_const hr)).exists
  have t := tendsto_natCast_atTop_atTop.const_mul_atTop hl
  filter_upwards [b,t.eventually (eventually_ge_atTop R),
    ((rate42_limit h η R).const_mul C).eventually_lt_const hr₂] with n a d p
  rw [dist_zero_right]
  exact (a R hr₁ d).trans_lt p

/-- The face weight moves with the board. Only its integrable first
moment envelope is used, so no pointwise limit of the weight is needed. -/
theorem weighted42_limit {f b : ℕ → ℝ → ℂ} {w : ℝ → ℝ} (iw : Integrable w)
    (ib : ∀ n,Integrable (b n)) (bw : ∀ n η,‖b n η‖*(1+|η|)≤w η)
    {K : ℝ} (hk : 0≤K) (m : ∀ᶠ n in atTop,Measurable (f n) ∧ ∀ η,‖f n η‖≤K*(1+|η|))
    (h : ∀ η,Tendsto (fun n => f n η) atTop (𝓝 0)) :
    (∀ᶠ n in atTop,Integrable (fun η => b n η*f n η)) ∧
    Tendsto (fun n => ∫ η,‖b n η*f n η‖) atTop (𝓝 0) := by
  have a : ∀ᶠ n in atTop,Integrable (fun η => b n η*f n η) ∧
      ∀ η,‖b n η*f n η‖≤K*w η := by
    filter_upwards [m] with n p
    have d (η) : ‖b n η*f n η‖≤K*w η := by
      rw [norm_mul]
      apply (mul_le_mul_of_nonneg_left (p.2 η) (norm_nonneg _)).trans
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (bw n η) hk
    exact ⟨(iw.const_mul K).mono' ((ib n).aestronglyMeasurable.mul p.1.aestronglyMeasurable)
      (ae_of_all _ d),d⟩
  refine ⟨a.mono (fun _ p => p.1),?_⟩
  rw [←show (∫ _ : ℝ,(0:ℝ))=0 by simp]
  apply tendsto_integral_filter_of_dominated_convergence (fun η => K*w η)
    (a.mono fun _ p => p.1.norm.aestronglyMeasurable) _ (iw.const_mul K)
  · apply ae_of_all
    intro η
    have z : Tendsto (fun n => w η*‖f n η‖) atTop (𝓝 0) := by simpa using (h η).norm.const_mul (w η)
    apply squeeze_zero (fun _ => norm_nonneg _) _ z
    intro n
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((le_mul_of_one_le_right (norm_nonneg _)
      (le_add_of_nonneg_right (abs_nonneg η))).trans (bw n η)) (norm_nonneg _)
  · exact a.mono fun n p => ae_of_all _ fun η => by simpa using p.2 η

end
end SlabHeat3D.EulerSum
