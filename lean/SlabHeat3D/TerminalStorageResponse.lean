import SlabHeat3D.FiniteStorageResponse
import SlabHeat3D.TemperatureFlow

namespace SlabHeat3D
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
noncomputable section
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
include hν hg hε
local notation "P" => preparedLaw n M ν g ε

omit hν hg hε in
private theorem small_bias : ∀ᶠ d in 𝓝 (0:ℝ), |d|≤1 := by
  filter_upwards [Ioo_mem_nhds (show (-1:ℝ)<0 by norm_num) (show (0:ℝ)<1 by norm_num)] with d hd
  exact abs_le.mpr ⟨hd.1.le,hd.2.le⟩

theorem storage_correlation_at_zero (j : Fin n) (T : ℝ≥0) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) :
    Tendsto (fun d => biasedStorageCorrelation n M ν g ε j d t) (𝓝 (0:ℝ))
      (𝓝 (biasedStorageCorrelation n M ν g ε j 0 t)) := by
  obtain ⟨B,hB,h0,h⟩ := physical_mixed_storage_window (M:=M) hν hg hε j (Nat.zero_lt_of_lt j.isLt) T
  let W := planeStorage (M:=M) ν g ε j
  let S := fun d (z : PreparedSample n M) => W (microPath ν g ε d z t)
  have hm (d) : Measurable (S d) := (planeStorage_continuous ν g ε j).measurable.comp (microPath_measurable_at hν hg hε d t)
  have hs (z) : Tendsto (fun d => S d z) (𝓝 (0:ℝ)) (𝓝 (S 0 z)) := by
    obtain ⟨Y,hY,_,_⟩ := physicalRecord_hasDerivAt hν hg hε T z
    let s : Icc (0:ℝ) T := ⟨t,ht⟩
    have hx : HasDerivAt (fun d => microPath ν g ε d z t) (Y s) 0 :=
      (ContinuousMap.evalCLM ℝ s : ThermalRecord n M T →L[ℝ] Phase n M).hasFDerivAt.comp_hasDerivAt 0 hY
    exact (planeStorage_continuous ν g ε j).continuousAt.tendsto.comp hx.continuousAt.tendsto
  apply tendsto_integral_filter_of_dominated_convergence (fun z => B z^2) _ _ hB.integrable_sq (ae_of_all _ fun z => (hs z).const_mul (sigma z.1.2))
  · exact Eventually.of_forall fun d => ((sigma_phase_continuous.measurable.comp measurable_fst).mul (hm d)).aestronglyMeasurable
  · filter_upwards [small_bias] with d hd; apply ae_of_all; intro z
    change |sigma z.1.2*S d z|≤_; rw [abs_mul,sq]
    exact mul_le_mul (h z).1 ((h z).2 d (hd.trans (by norm_num)) t ht) (abs_nonneg _) (h0 z)

private theorem integrated_storage_correlation_limit (j : Fin n) (T : ℝ≥0) :
    Tendsto (fun d => ∫ t in (0:ℝ)..T,biasedStorageCorrelation n M ν g ε j d t) (𝓝 (0:ℝ))
      (𝓝 (∫ t in (0:ℝ)..T,biasedStorageCorrelation n M ν g ε j 0 t)) := by
  obtain ⟨J,_,h⟩ := biased_storage_time_control (M:=M) hν hg hε j (Nat.zero_lt_of_lt j.isLt) T
  simp_rw [intervalIntegral.integral_of_le T.coe_nonneg]
  let L := volume.restrict (Ioc (0:ℝ) T)
  have ha : ∀ᵐ t ∂L,t ∈ Ioc (0:ℝ) T := ae_restrict_mem measurableSet_Ioc
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => J) ?_ ?_ (integrable_const _) ?_
  · filter_upwards [small_bias] with d hd
    exact (ContinuousOn.intervalIntegrable_of_Icc T.coe_nonneg (h d (hd.trans (by norm_num))).2.1).1.aestronglyMeasurable
  · filter_upwards [small_bias] with d hd; filter_upwards [ha] with t ht
    exact (h d (hd.trans (by norm_num))).2.2 t ⟨ht.1.le,ht.2⟩
  · filter_upwards [ha] with t ht
    exact storage_correlation_at_zero hν hg hε j T ⟨ht.1.le,ht.2⟩

/-- Two-sided derivative in the bath temperature difference. The source at
the initial time is the original signed face observable; the terminal test
is the original signed storage at the specified measuring plane. -/
theorem physical_terminal_storage_response (j : Fin n) (T : ℝ≥0) :
    HasDerivAt (fun d => ∫ z : PreparedSample n M,planeStorage ν g ε j (microPath ν g ε d z T) ∂P)
      (∫ u in (0:ℝ)..T, ∫ x, sigma x.2 * equilibriumTransition ν g ε u
        (planeStorage ν g ε j) x ∂gibbs n M ν g ε) 0 := by
  have hn := Nat.zero_lt_of_lt j.isLt
  have H : (∫ u in (0:ℝ)..T,biasedStorageCorrelation n M ν g ε j 0 u) =
      ∫ u in (0:ℝ)..T, ∫ x, sigma x.2 * equilibriumTransition ν g ε u
        (planeStorage ν g ε j) x ∂gibbs n M ν g ε := by
    apply intervalIntegral.integral_congr; intro u hu
    rw [uIcc_of_le T.coe_nonneg] at hu
    exact biasedStorageCorrelation_pairing (M:=M) hν hg hε j hn ⟨u,hu.1⟩ (by norm_num : |(0:ℝ)|≤2)
  rw [←H]
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply ((integrated_storage_correlation_limit (M:=M) hν hg hε j T).mono_left (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ))).congr'
  filter_upwards [self_mem_nhdsWithin,small_bias.filter_mono nhdsWithin_le_nhds] with d h0 hd
  have hd0 : d≠0 := h0
  have e := finite_storage_Duhamel (M:=M) hν hg hε j hn T hd
  have e0 := finite_storage_Duhamel (M:=M) hν hg hε j hn T (d:=0) (by norm_num)
  have hinit : biasedStorageMean n M ν g ε j d 0=biasedStorageMean n M ν g ε j 0 0 := by
    simp only [biasedStorageMean,microPath,Real.toNNReal_zero,preparedState_zero hν hg hε]
  rw [hinit] at e
  simp only [zero_mul,sub_eq_zero] at e0
  rw [←e0] at e
  rw [slope_def_field,sub_zero]
  change _ = (biasedStorageMean n M ν g ε j d T-biasedStorageMean n M ν g ε j 0 T)/d
  rw [e]; field_simp

end
end SlabHeat3D
