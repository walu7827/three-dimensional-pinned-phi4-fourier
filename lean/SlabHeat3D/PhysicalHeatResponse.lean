import SlabHeat3D.FiniteSourceResponse
import SlabHeat3D.BiasedHeat

namespace SlabHeat3D
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
noncomputable section
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
include hν hg hε
local notation "P" => preparedLaw n M ν g ε

def meanPhysicalHeat (n M : ℕ) [NeZero M] (ν g ε : ℝ) (T : ℝ≥0) (d : ℝ) :=
  ∫ z,recordQ ν g ε T (microPath ν g ε d z) ∂preparedLaw n M ν g ε

omit hν hg hε in
private theorem bias_near : ∀ᶠ d in 𝓝 (0:ℝ), |d|≤1 := by
  filter_upwards [Ioo_mem_nhds (show (-1:ℝ)<0 by norm_num) (show (0:ℝ)<1 by norm_num)] with d hd
  exact abs_le.mpr ⟨hd.1.le,hd.2.le⟩

/-- The physical biased two-time correlation converges to the actual
equilibrium correlation, at every time on a fixed finite slab. -/
theorem biased_correlation_at_zero (hn : 0<n) (T : ℝ≥0) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) :
    Tendsto (fun d => biasedSourceCorrelation n M ν g ε d t) (𝓝 (0:ℝ)) (𝓝 (sourceCorrelation n M ν g ε t)) := by
  obtain ⟨B,hB,h0,h⟩ := physical_source_L2_window (M:=M) hν hg hε hn T
  obtain ⟨K,_,hK,hk⟩ := physical_sigma_temperature_lipschitz (n:=n) (M:=M) hν hg hε T
  let S := fun d (z : PreparedSample n M) => sigma (microPath ν g ε d z t).2
  have hm (d) : Measurable (S d) := sigma_phase_continuous.measurable.comp (microPath_measurable_at hν hg hε d t)
  have hs (z) : Tendsto (fun d => S d z) (𝓝 (0:ℝ)) (𝓝 (S 0 z)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _
      (by simpa using ((continuous_abs.continuousAt (x:=(0:ℝ))).tendsto.const_mul (K z)))
    filter_upwards [bias_near] with d hd
    simpa only [sub_zero] using hk z d 0 hd (by norm_num) t ht
  have he : sourceCorrelation n M ν g ε t=∫ z : PreparedSample n M,sigma z.1.2*S 0 z ∂P := by
    simp only [sourceCorrelation,equilibriumSourceAt,S,microPath,Real.toNNReal_zero,preparedState_zero hν hg hε]
  rw [he]
  apply tendsto_integral_filter_of_dominated_convergence (fun z => B z^2) _ _ hB.integrable_sq (ae_of_all _ fun z => (hs z).const_mul (sigma z.1.2))
  · exact Eventually.of_forall fun d => ((sigma_phase_continuous.measurable.comp measurable_fst).mul (hm d)).aestronglyMeasurable
  · filter_upwards [bias_near] with d hd; apply ae_of_all; intro z
    have h1 := h z 0 (by norm_num) 0 ⟨le_rfl,T.coe_nonneg⟩
    simp only [microPath,Real.toNNReal_zero,preparedState_zero hν hg hε] at h1
    change |sigma z.1.2*S d z|≤_; rw [abs_mul,sq]
    exact mul_le_mul h1 (h z d (hd.trans (by norm_num)) t ht) (abs_nonneg _) (h0 z)

theorem physical_weighted_correlation_limit (hn : 0<n) (T : ℝ≥0) :
    Tendsto (fun d => ∫ t in (0:ℝ)..T,((T:ℝ)-t)*biasedSourceCorrelation n M ν g ε d t) (𝓝 (0:ℝ))
      (𝓝 (∫ t in (0:ℝ)..T,((T:ℝ)-t)*sourceCorrelation n M ν g ε t)) := by
  obtain ⟨J,hJ,h⟩ := biased_source_time_control (M:=M) hν hg hε hn T
  simp_rw [intervalIntegral.integral_of_le T.coe_nonneg]
  let L := volume.restrict (Ioc (0:ℝ) T)
  have ha : ∀ᵐ t ∂L,t ∈ Ioc (0:ℝ) T := ae_restrict_mem measurableSet_Ioc
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (T:ℝ)*J) ?_ ?_ (integrable_const _) ?_
  · filter_upwards [bias_near] with d hd
    have hc := (h d (hd.trans (by norm_num))).2.1
    have hi : IntervalIntegrable (fun t => ((T:ℝ)-t)*biasedSourceCorrelation n M ν g ε d t) volume 0 T :=
      ContinuousOn.intervalIntegrable_of_Icc T.coe_nonneg ((continuousOn_const.sub continuousOn_id).mul hc)
    exact hi.1.aestronglyMeasurable
  · filter_upwards [bias_near] with d hd; filter_upwards [ha] with t ht
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sub_nonneg.mpr ht.2)]
    exact mul_le_mul (sub_le_self _ ht.1.le) ((h d (hd.trans (by norm_num))).2.2 t ⟨ht.1.le,ht.2⟩) (abs_nonneg _) T.coe_nonneg
  · filter_upwards [ha] with t ht
    exact (biased_correlation_at_zero (M:=M) hν hg hε hn T ⟨ht.1.le,ht.2⟩).const_mul ((T:ℝ)-t)

/-- Exact fixed-slab finite-bias formula for the difference of mean net heats. -/
theorem physical_heat_finite_bias (hn : 0<n) (T : ℝ≥0) {d : ℝ} (hd : |d|≤1) :
    meanPhysicalHeat n M ν g ε T d-meanPhysicalHeat n M ν g ε T 0 =
      d*(area M*(T:ℝ)/2-∫ t in (0:ℝ)..T, ((T:ℝ)-t)*biasedSourceCorrelation n M ν g ε d t) := by
  have he := abs_le.mp hd
  have q := (biased_physical_heat_mean (M:=M) hν hg hε hn d (by linarith [he.1]) (by linarith [he.2]) T).2
  have q0 := (biased_physical_heat_mean (M:=M) hν hg hε hn 0 (by norm_num) (by norm_num) T).2
  change meanPhysicalHeat n M ν g ε T d = _ - ∫ t in (0:ℝ)..T,biasedSourceMean n M ν g ε d t at q
  change meanPhysicalHeat n M ν g ε T 0 = _ - ∫ t in (0:ℝ)..T,biasedSourceMean n M ν g ε 0 t at q0
  have e := integrated_source_Duhamel (M:=M) hν hg hε hn T hd
  have e0 := integrated_source_Duhamel (M:=M) hν hg hε hn T (d:=0) (by norm_num)
  have h0 : biasedSourceMean n M ν g ε d 0=biasedSourceMean n M ν g ε 0 0 := by
    simp only [biasedSourceMean,microPath,Real.toNNReal_zero,preparedState_zero hν hg hε]
  rw [h0] at e
  linarith only [q,q0,e,e0]

/-- Two-sided temperature derivative of the original mean net heat with
the signed, triangularly weighted equilibrium correlation. -/
theorem physical_heat_correlation_derivative (hn : 0<n) (T : ℝ≥0) :
    HasDerivAt (meanPhysicalHeat n M ν g ε T)
      (area M*(T:ℝ)/2-∫ t in (0:ℝ)..T,((T:ℝ)-t)*sourceCorrelation n M ν g ε t) 0 := by
  have h := (physical_weighted_correlation_limit (M:=M) hν hg hε hn T).const_sub (area M*(T:ℝ)/2)
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply (h.mono_left (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ))).congr'
  filter_upwards [self_mem_nhdsWithin,bias_near.filter_mono nhdsWithin_le_nhds] with d h0 hd
  have hd0 : d≠0 := h0
  rw [slope_def_field,sub_zero,physical_heat_finite_bias (M:=M) hν hg hε hn T hd]
  field_simp [hd0]

/-- At the original face area and observation time, the response equals
the equilibrium net-heat second moment and belongs to [0,1/2]. -/
theorem physical_net_heat_response (hn : 0<n) {T : ℝ≥0} (hT : 0<T) :
    let Q := fun z : PreparedSample n M => recordQ ν g ε T (microPath ν g ε 0 z)
    let J := deriv (meanPhysicalHeat n M ν g ε T) 0/(area M*(T:ℝ))
    J=(∫ z,(Q z)^2 ∂P)/(2*area M*(T:ℝ)) ∧ J ∈ Icc (0:ℝ) (1/2) := by
  have hv := equilibrium_V_correlation (M:=M) hν hg hε hn hT
  have hb := (equilibrium_V_bounds (M:=M) hν hg hε hn hT).2
  have hd := (physical_heat_correlation_derivative (M:=M) hν hg hε hn T).deriv
  have ht : (T:ℝ)≠0 := ne_of_gt hT
  have hM : area M≠0 := by unfold area; have := NeZero.pos M; positivity
  have he : (∫ u in (0:ℝ)..T, ((T:ℝ)-u)*sourceCorrelation n M ν g ε u) =
      (T:ℝ)*∫ u in (0:ℝ)..T,(1-u/(T:ℝ))*sourceCorrelation n M ν g ε u := by
    rw [←intervalIntegral.integral_const_mul]; apply intervalIntegral.integral_congr; intro u _; field_simp
  dsimp only at hv ⊢
  have eqn : deriv (meanPhysicalHeat n M ν g ε T) 0/(area M*(T:ℝ)) =
      (∫ z,(recordQ ν g ε T (microPath ν g ε 0 z))^2 ∂P)/(2*area M*(T:ℝ)) := by
    rw [hd,he,hv]; field_simp
  exact ⟨eqn,eqn.symm ▸ hb⟩

end
end SlabHeat3D
