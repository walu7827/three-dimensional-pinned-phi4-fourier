import SlabHeat3D.SourceDuhamel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

namespace SlabHeat3D
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
noncomputable section
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
include hν hg hε
local notation "P" => preparedLaw n M ν g ε

/-- On a fixed finite window, the physical mean and biased correlation are
continuous in time. The bound on the latter is uniform over physical biases. -/
theorem biased_source_time_control (hn : 0<n) (T : ℝ≥0) :
    ∃ J : ℝ, 0≤J ∧ ∀ d : ℝ, |d|≤2 →
      ContinuousOn (biasedSourceMean n M ν g ε d) (Icc (0:ℝ) T) ∧
      ContinuousOn (biasedSourceCorrelation n M ν g ε d) (Icc (0:ℝ) T) ∧
      ∀ t ∈ Icc (0:ℝ) T, |biasedSourceCorrelation n M ν g ε d t| ≤ J := by
  letI : IsProbabilityMeasure P := prepared_probability hν hg hε
  obtain ⟨B,hB,hB0,hb⟩ := physical_source_L2_window (M:=M) hν hg hε hn T
  refine ⟨∫ z,B z^2 ∂P,integral_nonneg (fun _ => sq_nonneg _),?_⟩
  intro d hd
  let S := fun t (z : PreparedSample n M) => sigma (microPath ν g ε d z t).2
  let C := fun t (z : PreparedSample n M) => sigma z.1.2*S t z
  have hm (t) : Measurable (S t) := sigma_phase_continuous.measurable.comp (microPath_measurable_at hν hg hε d t)
  have hc (z) : Continuous (fun t => S t z) := sigma_phase_continuous.comp ((preparedState_continuous hν hg hε d z).comp continuous_real_toNNReal)
  have hcm (t) : Measurable (C t) := (sigma_phase_continuous.measurable.comp measurable_fst).mul (hm t)
  have hcc (z) : Continuous (fun t => C t z) := continuous_const.mul (hc z)
  have hbound (t) (ht : t ∈ Icc (0:ℝ) T) (z) : ‖C t z‖≤B z^2 := by
    have h := hb z 0 (by norm_num) 0 ⟨le_rfl,T.coe_nonneg⟩
    simp only [microPath,Real.toNNReal_zero,preparedState_zero hν hg hε] at h
    change |sigma z.1.2*S t z|≤_; rw [abs_mul,sq]
    exact mul_le_mul h (hb z d hd t ht) (abs_nonneg _) (hB0 z)
  refine ⟨?_,?_,?_⟩
  · intro a ha
    apply tendsto_integral_filter_of_dominated_convergence B _ _ (hB.integrable (by norm_num)) (ae_of_all _ (fun z => (hc z).continuousWithinAt))
    · exact Eventually.of_forall fun t => (hm t).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with t ht; exact ae_of_all _ fun z => hb z d hd t ht
  · intro a ha
    apply tendsto_integral_filter_of_dominated_convergence (fun z => B z^2) _ _ hB.integrable_sq (ae_of_all _ (fun z => (hcc z).continuousWithinAt))
    · exact Eventually.of_forall fun t => (hcm t).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with t ht; exact ae_of_all _ (hbound t ht)
  · intro t ht; exact norm_integral_le_of_norm_le hB.integrable_sq (ae_of_all _ (hbound t ht))

/-- Exact finite-bias Duhamel identity for the physical quadratic surface
source, with its true initial Gibbs distribution and two-time correlation. -/
theorem finite_source_Duhamel (hn : 0<n) (T : ℝ≥0) {d : ℝ} (hd : |d|≤1) :
    biasedSourceMean n M ν g ε d T-biasedSourceMean n M ν g ε d 0 =
      d*∫ u in (0:ℝ)..T,biasedSourceCorrelation n M ν g ε d u := by
  obtain ⟨_,_,h⟩ := biased_source_time_control (M:=M) hν hg hε hn T
  obtain ⟨hm,hc,_⟩ := h d (hd.trans (by norm_num))
  have hi := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le T.coe_nonneg hm
    (fun t ht => biased_source_right_derivative (M:=M) hν hg hε hn hd ht.1.le)
    (ContinuousOn.intervalIntegrable_of_Icc T.coe_nonneg (continuousOn_const.mul hc))
  rw [←hi,intervalIntegral.integral_const_mul]

/-- Finite-bias, triangularly weighted change of the integrated physical
source. The weight follows from integration by parts on the actual mean. -/
theorem integrated_source_Duhamel (hn : 0<n) (T : ℝ≥0) {d : ℝ} (hd : |d|≤1) :
    (∫ t in (0:ℝ)..T, biasedSourceMean n M ν g ε d t) - (T:ℝ)*biasedSourceMean n M ν g ε d 0 =
      d*∫ t in (0:ℝ)..T, ((T:ℝ)-t)*biasedSourceCorrelation n M ν g ε d t := by
  let m := biasedSourceMean n M ν g ε d
  let c := biasedSourceCorrelation n M ν g ε d
  obtain ⟨_,_,h⟩ := biased_source_time_control (M:=M) hν hg hε hn T
  obtain ⟨hm,hc,_⟩ := h d (hd.trans (by norm_num))
  have hw : Continuous (fun t : ℝ => (T:ℝ)-t) := continuous_const.sub continuous_id
  have hw' (t : ℝ) : HasDerivAt (fun s : ℝ => (T:ℝ)-s) (-1) t := by simpa using (hasDerivAt_const t (T:ℝ)).sub (hasDerivAt_id t)
  have e := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDeriv_right (a:=(0:ℝ)) (b:=(T:ℝ)) hw.continuousOn
    (uIcc_of_le T.coe_nonneg ▸ hm) (fun x _ => (hw' x).hasDerivWithinAt)
    (fun x hx => biased_source_right_derivative (M:=M) hν hg hε hn hd (by simpa [min_eq_left T.coe_nonneg] using hx.1.le))
    (intervalIntegrable_const (c:=(-1:ℝ)))
    (ContinuousOn.intervalIntegrable_of_Icc T.coe_nonneg (continuousOn_const.mul hc))
  change (∫ x in (0:ℝ)..T,((T:ℝ)-x)*(d*c x)) =
    ((T:ℝ)-(T:ℝ))*m T-((T:ℝ)-0)*m 0-∫ x in (0:ℝ)..T,(-1:ℝ)*m x at e
  simp only [sub_self,zero_mul,zero_sub,sub_zero,neg_one_mul,intervalIntegral.integral_neg] at e
  have e' : (∫ x in (0:ℝ)..T,((T:ℝ)-x)*(d*c x)) = d*∫ x in (0:ℝ)..T,((T:ℝ)-x)*c x := by
    rw [←intervalIntegral.integral_const_mul]; apply intervalIntegral.integral_congr; intro x _; ring
  rw [e'] at e; change (∫ x in (0:ℝ)..T,m x)-(T:ℝ)*m 0=_; linarith only [e]

end
end SlabHeat3D
