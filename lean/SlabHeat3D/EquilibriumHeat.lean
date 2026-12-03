import SlabHeat3D.EquilibriumLaw
import SlabHeat3D.InitialHeat

/-! Removing the heat-weight clipping in mean square on the original equal-temperature slab. -/
namespace SlabHeat3D
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal BigOperators Topology
noncomputable section
variable {n M : ℕ} [NeZero M]

private def cut (r : ℝ≥0) (p : ℝ) := max (-(r:ℝ)) (min (r:ℝ) p)

private theorem cut_sq (r : ℝ≥0) (p : ℝ) : (cut r p)^2 ≤ p^2 := by
  by_cases hp : 0≤p
  · have hm := le_min r.coe_nonneg hp
    rw [cut,max_eq_right (le_trans (neg_nonpos.mpr r.coe_nonneg) hm)]
    exact pow_le_pow_left₀ hm (min_le_right ..) _
  · have hp' : p ≤ 0 := (lt_of_not_ge hp).le
    rw [cut,min_eq_right (hp'.trans r.coe_nonneg)]
    have h₁ := le_max_right (-(r:ℝ)) p
    have h₂ := max_le (neg_nonpos.mpr r.coe_nonneg) hp'
    nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (neg_nonneg.mpr (add_nonpos h₂ hp'))]

private theorem cut_difference {r s : ℝ≥0} (hrs : r≤s) (p c : ℝ) :
    (c*cut s p-c*cut r p)^2+(c*cut r p)^2 ≤ (c*cut s p)^2 := by
  have h : 0 ≤ cut r p*(cut s p-cut r p) := by
    by_cases hp : 0≤p
    · have hr := le_min r.coe_nonneg hp
      have hs := le_min s.coe_nonneg hp
      simp only [cut,max_eq_right ((neg_nonpos.mpr r.coe_nonneg).trans hr),
        max_eq_right ((neg_nonpos.mpr s.coe_nonneg).trans hs)]
      exact mul_nonneg hr (sub_nonneg.mpr (min_le_min_right _ (show (r:ℝ) ≤ s from hrs)))
    · have hp' : p≤0 := (lt_of_not_ge hp).le
      simp only [cut,min_eq_right (hp'.trans r.coe_nonneg),min_eq_right (hp'.trans s.coe_nonneg)]
      exact mul_nonneg_of_nonpos_of_nonpos (max_le (neg_nonpos.mpr r.coe_nonneg) hp')
        (sub_nonpos.mpr (max_le_max_right _ (neg_le_neg (show (r:ℝ) ≤ s from hrs))))
  nlinarith [mul_nonneg (sq_nonneg c) h]

/-- Clipping can only decrease the squared signed port power, at any temperature difference. -/
theorem boundedHeatWeight_sq_le (ν g ε d : ℝ) (r t : ℝ≥0) (i : BathPort M) (z : PreparedSample n M) :
    (boundedHeatWeight r ν g ε d t i z)^2 ≤ (heatWeight ν g ε d t i z)^2 := by
  change (signedHeatFactor d i * cut r _)^2 ≤ (signedHeatFactor d i * _)^2
  rw [mul_pow,mul_pow]
  exact mul_le_mul_of_nonneg_left (cut_sq ..) (sq_nonneg _)

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
local notation "P" => preparedLaw n M ν g ε
include hν hg hε

theorem equilibrium_heat_power (hn : 0<n) (t : ℝ≥0) :
    (∫ z, ∑ i, (heatWeight ν g ε 0 t i z)^2 ∂P) = area M := by
  let F := fun x : Phase n M => ∑ i, (signedHeatFactor 0 i*x.2 (heatSite i))^2
  have hm : Measurable F := Finset.measurable_sum _ fun i _ =>
    (measurable_const.mul ((measurable_pi_apply _).comp measurable_snd)).pow_const _
  have ht := (preparedState_equilibrium_law (M:=M) hn hν hg hε t).integral_comp hm.aestronglyMeasurable
  have h0 := (preparedState_initial_law (n:=n) (M:=M) hν hg hε 0).integral_comp hm.aestronglyMeasurable
  exact ht.trans (h0.symm.trans (initial_heat_power hν hg hε))

private theorem clipped_power_const (hn : 0<n) (r t : ℝ≥0) :
    boundedHeatPower n M ν g ε 0 r t = boundedHeatPower n M ν g ε 0 r 0 := by
  let F := fun x : Phase n M => ∑ i, (signedHeatFactor 0 i*cut r (x.2 (heatSite i)))^2
  have hm : Measurable F := Finset.measurable_sum _ fun i _ =>
    (measurable_const.mul (measurable_const.max (measurable_const.min
      ((measurable_pi_apply _).comp measurable_snd)))).pow_const _
  exact ((preparedState_equilibrium_law (M:=M) hn hν hg hε t).integral_comp hm.aestronglyMeasurable).trans
    ((preparedState_initial_law (n:=n) (M:=M) hν hg hε 0).integral_comp hm.aestronglyMeasurable).symm

private theorem power_limit :
    Tendsto (fun r : ℕ => boundedHeatPower n M ν g ε 0 r 0) atTop (𝓝 (area M)) := by
  let B := fun r : ℕ => fun z : PreparedSample n M => ∑ i, (boundedHeatWeight r ν g ε 0 0 i z)^2
  let F := fun z : PreparedSample n M => ∑ i, (heatWeight ν g ε 0 0 i z)^2
  rw [← initial_heat_power (n:=n) (M:=M) hν hg hε]
  apply tendsto_integral_of_dominated_convergence (F:=B) (f:=F) F
  · intro r; exact (Finset.measurable_sum _ (fun i _ =>
      ((boundedHeatWeight_measurable hν hg hε r 0 0 i).mono ((bathFiltration n M).le 0) le_rfl).pow_const 2)).aestronglyMeasurable
  · exact integrable_finset_sum _ fun i _ => (initial_heatWeight_L2 hν hg hε i).integrable_sq
  · intro r; filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
    apply Finset.sum_le_sum
    intro i _
    change (signedHeatFactor 0 i * cut r _)^2 ≤ (signedHeatFactor 0 i * _)^2
    rw [mul_pow,mul_pow]
    exact mul_le_mul_of_nonneg_left (cut_sq ..) (sq_nonneg _)
  · filter_upwards with z
    obtain ⟨R,hR⟩ := boundedHeatWeight_on_record hν hg hε 0 0 z
    obtain ⟨K,hK⟩ := exists_nat_ge R
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop K] with r hr
    exact Finset.sum_congr rfl fun i _ => congrArg (fun v : ℝ => v^2)
      (hR r (hK.trans (by exact_mod_cast hr)) 0 le_rfl i).symm

omit hν hg hε in
private theorem lp_square (H : Lp ℝ 2 P) : ‖H‖^2 = ∫ z, (H z)^2 ∂P := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]

private theorem clipped_norm_limit (hn : 0<n) (T : ℝ≥0) :
    Tendsto (fun r : ℕ => ‖boundedHeatIntegral (n:=n) (M:=M) hν hg hε r T 0‖^2) atTop
      (𝓝 ((T:ℝ)*area M)) := by
  apply (tendsto_const_nhds.mul (power_limit (n:=n) (M:=M) hν hg hε) : Tendsto
    (fun r : ℕ => (T:ℝ)*boundedHeatPower n M ν g ε 0 r 0) atTop _).congr
  intro r
  rw [lp_square,boundedHeatIntegral_isometry]
  simp_rw [clipped_power_const hν hg hε hn (r:ℝ≥0)]
  simp [intervalIntegral.integral_const,smul_eq_mul]

private theorem grid_radius_bound {r s : ℝ≥0} (hrs : r≤s) (T : ℝ≥0) (d : ℝ) (N : ℕ) :
    dist (uniformHeatL2 (n:=n) (M:=M) hν hg hε s T d N)
      (uniformHeatL2 (n:=n) (M:=M) hν hg hε r T d N)^2 + ‖uniformHeatL2 (n:=n) (M:=M) hν hg hε r T d N‖^2 ≤
      ‖uniformHeatL2 (n:=n) (M:=M) hν hg hε s T d N‖^2 := by
  let t := uniformHeatGrid T N
  let H := fun a : ℝ≥0 => uniformHeatL2 (n:=n) (M:=M) hν hg hε a T d N
  let A := fun a : ℝ≥0 => fun k : ℕ => boundedHeatWeight (n:=n) (M:=M) a ν g ε d (t k)
  let C := fun k i => A s k i-A r k i
  have he (a : ℝ≥0) : ⇑(H a) =ᵐ[P] gridHeat t (A a) N := (uniformHeatSum_L2 hν hg hε a T d N).coeFn_toLp
  have hnrm (a : ℝ≥0) : ‖H a‖^2 = ∫ z, (gridHeat t (A a) N z)^2 ∂P :=
    (lp_square _).trans (integral_congr_ae ((he a).pow_const 2))
  have hdist : dist (H s) (H r)^2 = ∫ z, (gridHeat t C N z)^2 ∂P := by
    rw [dist_eq_norm,lp_square,gridHeat_sub]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (H s) (H r),he r,he s] with z hz h₁ h₂
    simp only [hz,Pi.sub_apply,h₁,h₂]
  have hL (a : ℝ≥0) (k : ℕ) (i : BathPort M) : MemLp (A a k i) 2 P := boundedHeatWeight_L2 hν hg hε a d (t k) i
  have hm (a : ℝ≥0) (k : ℕ) (i : BathPort M) : Measurable[bathFiltration n M (t k)] (A a k i) :=
    boundedHeatWeight_measurable hν hg hε a d (t k) i
  change dist (H s) (H r)^2 + ‖H r‖^2 ≤ ‖H s‖^2
  rw [hdist,hnrm r,hnrm s,gridHeat_isometry hν hg hε t (A:=C) (fun k i => (hm s k i).sub (hm r k i))
    (fun k i => (hL s k i).sub (hL r k i)),gridHeat_isometry hν hg hε t (hm r) (hL r),
    gridHeat_isometry hν hg hε t (hm s) (hL s),← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  simp_rw [integral_const_mul]
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (NNReal.coe_nonneg _)
  have hci : Integrable (fun z => ∑ i, (C k i z)^2) P := integrable_finset_sum _ fun i _ =>
    ((hL s k i).sub (hL r k i)).integrable_sq
  have hai (a : ℝ≥0) : Integrable (fun z => ∑ i, (A a k i z)^2) P := integrable_finset_sum _ fun i _ =>
    (hL a k i).integrable_sq
  rw [← integral_add hci (hai r)]
  apply integral_mono (hci.add (hai r)) (hai s)
  intro z
  simp only [Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => cut_difference hrs (faceMomentum ν g ε d (t k) i z) (signedHeatFactor d i)

private theorem radius_bound {r s : ℝ≥0} (hrs : r≤s) (T : ℝ≥0) (d : ℝ) :
    dist (boundedHeatIntegral (n:=n) (M:=M) hν hg hε s T d)
      (boundedHeatIntegral (n:=n) (M:=M) hν hg hε r T d)^2 + ‖boundedHeatIntegral (n:=n) (M:=M) hν hg hε r T d‖^2 ≤
      ‖boundedHeatIntegral (n:=n) (M:=M) hν hg hε s T d‖^2 := by
  have ht (a : ℝ≥0) := uniformHeatL2_tendsto (n:=n) (M:=M) hν hg hε a T d
  exact le_of_tendsto_of_tendsto' ((((ht s).dist (ht r)).pow 2).add ((ht r).norm.pow 2)) ((ht s).norm.pow 2)
    (fun N => grid_radius_bound hν hg hε hrs T d N)

/-- The square-norm comparison between radii upgrades convergence of the physical
powers to convergence of the stochastic integrals. Applied below at zero and nonzero bias. -/
theorem heat_limit_of_clipped_power (T : ℝ≥0) (d C : ℝ) (V : PreparedSample n M → ℝ)
    (hpow : Tendsto (fun r : ℕ => ‖boundedHeatIntegral (n:=n) (M:=M) hν hg hε (r:ℝ≥0) T d‖^2) atTop (𝓝 C))
    (hrec : ∀ᵐ z ∂P, ∀ᶠ r : ℕ in atTop, boundedHeatIntegral (n:=n) (M:=M) hν hg hε (r:ℝ≥0) T d z = V z) :
    ∃ Y : Lp ℝ 2 P, Tendsto (fun r : ℕ => boundedHeatIntegral (n:=n) (M:=M) hν hg hε (r:ℝ≥0) T d) atTop (𝓝 Y) ∧
      ⇑Y =ᵐ[P] V ∧ ‖Y‖^2=C := by
  let H := fun r : ℕ => boundedHeatIntegral (n:=n) (M:=M) hν hg hε (r:ℝ≥0) T d
  have hC : CauchySeq H := by
    apply Metric.cauchySeq_iff.mpr
    intro e he
    obtain ⟨K,hK⟩ := Metric.cauchySeq_iff.mp hpow.cauchySeq (e^2) (sq_pos_of_pos he)
    refine ⟨K,fun i hi j hj => ?_⟩
    have ha (u v : ℕ) (h : u≤v) (hu : K≤u) (hv : K≤v) : dist (H v) (H u) < e := by
      have hh := radius_bound (n:=n) (M:=M) hν hg hε (show (u:ℝ≥0) ≤ v by exact_mod_cast h) T d
      have hd := hK v hv u hu
      change dist (‖H v‖^2) (‖H u‖^2) < e^2 at hd
      rw [Real.dist_eq] at hd
      change dist (H v) (H u)^2 + ‖H u‖^2 ≤ ‖H v‖^2 at hh
      exact lt_of_not_ge fun hge => by
        have := pow_le_pow_left₀ he.le hge 2
        linarith [(le_abs_self (‖H v‖^2-‖H u‖^2))]
    rcases le_total i j with hij|hji
    · rw [dist_comm]; exact ha i j hij hi hj
    · exact ha j i hji hj hi
  obtain ⟨Y,hY⟩ := cauchySeq_tendsto_of_complete hC
  refine ⟨Y,hY,?_,tendsto_nhds_unique (hY.norm.pow 2) hpow⟩
  obtain ⟨j,hj,hae⟩ := (tendstoInMeasure_of_tendsto_Lp hY).exists_seq_tendsto_ae
  filter_upwards [hae,hrec] with z hz hrec
  exact tendsto_nhds_unique hz (tendsto_const_nhds.congr' ((hj.tendsto_atTop.eventually hrec).mono fun k hk => hk.symm))

/-- Localization in the original face momenta can be removed in L². -/
theorem equilibrium_heat_L2_limit (hn : 0<n) (T : ℝ≥0) :
    ∃ Y : Lp ℝ 2 P,
      Tendsto (fun r : ℕ => boundedHeatIntegral (n:=n) (M:=M) hν hg hε (r:ℝ≥0) T 0) atTop (𝓝 Y) ∧
      (⇑Y =ᵐ[P] fun z => recordQ ν g ε T (microPath ν g ε 0 z) + recordS T (microPath ν g ε 0 z)) ∧
      ‖Y‖^2=(T:ℝ)*area M := by
  exact heat_limit_of_clipped_power hν hg hε T 0 _ _ (clipped_norm_limit hν hg hε hn T)
    (boundedHeatIntegral_eventually_eq_record hn hν hg hε T)

/-- The untruncated signed bath heat plus its integrated source has the exact
second moment T M² on the original three-dimensional equilibrium trajectory. -/
theorem equilibrium_physical_heat_isometry (hn : 0<n) (T : ℝ≥0) :
    (∫ z, (recordQ ν g ε T (microPath ν g ε 0 z) + recordS T (microPath ν g ε 0 z))^2 ∂P) =
      (T:ℝ)*area M := by
  obtain ⟨Y,_,he,hv⟩ := equilibrium_heat_L2_limit (M:=M) hν hg hε hn T
  exact (integral_congr_ae (he.pow_const 2)).symm.trans ((lp_square Y).symm.trans hv)

/-- Every mean-square limit of these zero-mean original Brownian heat sums also has zero mean. -/
theorem mean_of_heat_limit (T : ℝ≥0) (d : ℝ) {Y : Lp ℝ 2 P} {V : PreparedSample n M → ℝ}
    (hy : Tendsto (fun r : ℕ => boundedHeatIntegral hν hg hε (r:ℝ≥0) T d) atTop (𝓝 Y))
    (he : ⇑Y =ᵐ[P] V) : (∫ z, V z ∂P)=0 := by
  letI := prepared_probability (n:=n) (M:=M) hν hg hε
  let c : Lp ℝ 2 P := (memLp_const (1:ℝ)).toLp _
  have hc : ⇑c =ᵐ[P] fun _ => (1:ℝ) := (memLp_const (p:=2) (1:ℝ)).coeFn_toLp
  have hi (H : Lp ℝ 2 P) : inner ℝ c H = ∫ z, H z ∂P := by
    rw [L2.inner_def]; apply integral_congr_ae
    filter_upwards [hc] with z hz
    rw [hz]; exact mul_one _
  rw [← integral_congr_ae he,← hi]
  apply tendsto_nhds_unique ((continuous_const.inner continuous_id : Continuous
    (fun H : Lp ℝ 2 P => inner ℝ c H)).continuousAt.tendsto.comp hy)
  exact tendsto_const_nhds.congr fun r => ((hi _).trans (boundedHeatIntegral_mean hν hg hε (r:ℝ≥0) T d)).symm

theorem equilibrium_physical_heat_mean (hn : 0<n) (T : ℝ≥0) :
    (∫ z, recordQ ν g ε T (microPath ν g ε 0 z) + recordS T (microPath ν g ε 0 z) ∂P) = 0 := by
  obtain ⟨Y,hy,he,_⟩ := equilibrium_heat_L2_limit (M:=M) hν hg hε hn T
  exact mean_of_heat_limit hν hg hε T 0 hy he


end
end SlabHeat3D
