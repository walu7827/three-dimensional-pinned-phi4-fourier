import SlabHeat3D.KickScore
/-! First time derivative of the true finite-slab prepared law on compact
spatial tests, using its drift and its exact reservoir Gaussian shift. -/
namespace SlabHeat3D
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
include hν hg hε
local notation "P" => preparedLaw n M ν g ε
local notation "G" => gibbs n M ν g ε

omit hν hg hε in
private theorem density_measurable (d t : ℝ) : Measurable (kickDensity (n:=n) (M:=M) d t) := by
  unfold kickDensity kickFactor; fun_prop

/-- A finite physical kick can be tested against a real-valued Gibbs-measurable
observable by inserting its exact density in the original Gibbs expectation. -/
theorem physical_bathOnly_integral (hn : 0<n) {t : ℝ} (ht : 0<t) (d : ℝ) {f : Phase n M → ℝ}
    (hf : AEStronglyMeasurable f G) :
    (∫ z,f (bathOnlyState d z t) ∂P) = ∫ x,kickDensity d t x*f x ∂G := by
  let s : ℝ≥0 := ⟨t,ht.le⟩
  have hl := physical_bathOnly_law (M:=M) hν hg hε (h:=s) ht hn d
  have htest := hl.integral_comp (hf.mono_ac (withDensity_absolutelyContinuous _ _))
  change (∫ z,f (bathOnlyState d z t) ∂P) = _ at htest
  rw [htest]
  change (∫ x,f x ∂(G).withDensity (fun y => ENNReal.ofReal (kickDensity d t y))) = _
  rw [integral_withDensity_eq_integral_toReal_smul (density_measurable d t).ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)) f]
  apply integral_congr_ae; apply ae_of_all; intro x
  have hR : 0≤kickDensity d t x := Finset.prod_nonneg (fun i _ => mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.exp_pos _).le)
  exact congrArg (fun a : ℝ => a*f x) (ENNReal.toReal_ofReal hR)

/-- For every Gibbs L² test the difference of the two physical kick means,
divided by their common window duration, converges to the signed source pairing. -/
theorem physical_bathOnly_weak_score (hn : 0<n) {d : ℝ} (hd : |d|≤2) {f : Phase n M → ℝ} (hf : MemLp f 2 G) :
    Tendsto (fun t => ((∫ z,f (bathOnlyState d z t) ∂P)-(∫ z,f (bathOnlyState 0 z t) ∂P))/t)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ x, (d*sigma x.2)*f x ∂G)) := by
  obtain ⟨B,hB,_,hb,hs⟩ := physical_kick_quotient_domination (n:=n) (M:=M) hν hg hε hn hd
  obtain ⟨C,hC,_,hc⟩ := physical_kick_envelope (n:=n) (M:=M) hν hg hε hn
  have hw : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioc (0:ℝ) (1/16) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ)<1/16 by norm_num))] with t ht hl using ⟨ht,le_of_lt hl⟩
  have hi := hB.integrable_mul hf.norm
  have hconv : Tendsto (fun t => ∫ x,kickQuotient d t x*f x ∂G) (𝓝[>] (0:ℝ)) (𝓝 (∫ x,(d*sigma x.2)*f x ∂G)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => B x*‖f x‖) ?_ ?_ hi ?_
    · exact Eventually.of_forall fun t => (((density_measurable d t).sub (density_measurable 0 t)).div_const t).aestronglyMeasurable.mul hf.aestronglyMeasurable
    · filter_upwards [hw] with t ht; apply ae_of_all; intro x
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hb t ht x) (norm_nonneg _)
    · apply ae_of_all; intro x
      exact (physical_kick_quotient_tendsto hd x).mul_const (f x)
  apply hconv.congr'
  filter_upwards [hw] with t ht
  rw [physical_bathOnly_integral hν hg hε hn ht.1 d hf.aestronglyMeasurable,
      physical_bathOnly_integral hν hg hε hn ht.1 0 hf.aestronglyMeasurable]
  have hir (e : ℝ) (he : |e|≤2) : Integrable (fun x => kickDensity e t x*f x) G := by
    apply (hC.integrable_mul hf.norm).mono' ((density_measurable e t).aestronglyMeasurable.mul hf.aestronglyMeasurable)
    apply ae_of_all; intro x
    have hR : 0≤kickDensity e t x := Finset.prod_nonneg (fun i _ => mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.exp_pos _).le)
    change ‖kickDensity e t x*f x‖ ≤ C x*‖f x‖
    rw [norm_mul,Real.norm_of_nonneg hR]
    exact mul_le_mul_of_nonneg_right (hc e he t ⟨ht.1.le,ht.2⟩ x).1 (norm_nonneg _)
  rw [←integral_sub (hir d hd) (hir 0 (by norm_num)),←integral_div]
  apply integral_congr_ae; apply ae_of_all; intro x; unfold kickQuotient; ring

/-- Initial right time derivative for the true biased microscopic evolution from
the interacting Gibbs law, for every compactly supported spatial C¹ test. -/
theorem physical_prepared_weak_score (hn : 0<n) {d : ℝ} (hd : |d|≤2) {f : Phase n M → ℝ}
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    Tendsto (fun t => ((∫ z,f (microPath ν g ε d z t) ∂P)-(∫ x,f x ∂G))/t)
      (𝓝[>] (0:ℝ)) (𝓝 (d*∫ x,sigma x.2*f x ∂G)) := by
  letI := gibbs_probability (n:=n) (M:=M) hν hg hε
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hf.continuous
  have h2 : MemLp f 2 G := (memLp_const (μ:=G) C).mono hf.continuous.aestronglyMeasurable (ae_of_all _ (fun x => (hC x).trans (le_abs_self _)))
  have h := (physical_first_window_reduction hν hg hε hn hd hf hc).add (physical_bathOnly_weak_score hν hg hε hn hd h2)
  simp only [zero_add] at h
  have he : (∫ x,(d*sigma x.2)*f x ∂G)=d*∫ x,sigma x.2*f x ∂G := by simp_rw [mul_assoc]; rw [integral_const_mul]
  rw [he] at h
  apply h.congr; intro t; ring

end
end SlabHeat3D
