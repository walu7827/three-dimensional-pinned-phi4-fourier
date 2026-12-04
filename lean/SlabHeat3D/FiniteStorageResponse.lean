import SlabHeat3D.StorageDuhamel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

namespace SlabHeat3D
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
noncomputable section
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
variable (j : Fin n)
include hν hg hε
local notation "P" => preparedLaw n M ν g ε

/-- On a fixed finite window, the physical mean and biased correlation are
continuous in time. The bound on the latter is uniform over physical biases. -/
theorem biased_storage_time_control (hn : 0<n) (T : ℝ≥0) :
    ∃ J : ℝ, 0≤J ∧ ∀ d : ℝ, |d|≤2 →
      ContinuousOn (biasedStorageMean n M ν g ε j d) (Icc (0:ℝ) T) ∧
      ContinuousOn (biasedStorageCorrelation n M ν g ε j d) (Icc (0:ℝ) T) ∧
      ∀ t ∈ Icc (0:ℝ) T, |biasedStorageCorrelation n M ν g ε j d t| ≤ J := by
  letI : IsProbabilityMeasure P := prepared_probability hν hg hε
  obtain ⟨B,hB,hB0,hb⟩ := physical_mixed_storage_window (M:=M) hν hg hε j hn T
  refine ⟨∫ z,B z^2 ∂P,integral_nonneg (fun _ => sq_nonneg _),?_⟩
  intro d hd
  let S := fun t (z : PreparedSample n M) => planeStorage ν g ε j (microPath ν g ε d z t)
  let C := fun t (z : PreparedSample n M) => sigma z.1.2*S t z
  have hm (t) : Measurable (S t) := (planeStorage_continuous ν g ε j).measurable.comp (microPath_measurable_at hν hg hε d t)
  have hc (z) : Continuous (fun t => S t z) := (planeStorage_continuous ν g ε j).comp ((preparedState_continuous hν hg hε d z).comp continuous_real_toNNReal)
  have hcm (t) : Measurable (C t) := (sigma_phase_continuous.measurable.comp measurable_fst).mul (hm t)
  have hcc (z) : Continuous (fun t => C t z) := continuous_const.mul (hc z)
  have hbound (t) (ht : t ∈ Icc (0:ℝ) T) (z) : ‖C t z‖≤B z^2 := by
    have h := (hb z).1
    change |sigma z.1.2*S t z|≤_; rw [abs_mul,sq]
    exact mul_le_mul h ((hb z).2 d hd t ht) (abs_nonneg _) (hB0 z)
  refine ⟨?_,?_,?_⟩
  · intro a ha
    apply tendsto_integral_filter_of_dominated_convergence B _ _ (hB.integrable (by norm_num)) (ae_of_all _ (fun z => (hc z).continuousWithinAt))
    · exact Eventually.of_forall fun t => (hm t).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with t ht; exact ae_of_all _ fun z => (hb z).2 d hd t ht
  · intro a ha
    apply tendsto_integral_filter_of_dominated_convergence (fun z => B z^2) _ _ hB.integrable_sq (ae_of_all _ (fun z => (hcc z).continuousWithinAt))
    · exact Eventually.of_forall fun t => (hcm t).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with t ht; exact ae_of_all _ (hbound t ht)
  · intro t ht; exact norm_integral_le_of_norm_le hB.integrable_sq (ae_of_all _ (hbound t ht))

/-- Exact finite-bias Duhamel identity for the actual plane storage, with its true initial Gibbs distribution and two-time correlation. -/
theorem finite_storage_Duhamel (hn : 0<n) (T : ℝ≥0) {d : ℝ} (hd : |d|≤1) :
    biasedStorageMean n M ν g ε j d T-biasedStorageMean n M ν g ε j d 0 =
      d*∫ u in (0:ℝ)..T,biasedStorageCorrelation n M ν g ε j d u := by
  obtain ⟨_,_,h⟩ := biased_storage_time_control (M:=M) hν hg hε j hn T
  obtain ⟨hm,hc,_⟩ := h d (hd.trans (by norm_num))
  have hi := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le T.coe_nonneg hm
    (fun t ht => biased_storage_right_derivative (M:=M) hν hg hε j hn hd ht.1.le)
    (ContinuousOn.intervalIntegrable_of_Icc T.coe_nonneg (continuousOn_const.mul hc))
  rw [←hi,intervalIntegral.integral_const_mul]

end
end SlabHeat3D
