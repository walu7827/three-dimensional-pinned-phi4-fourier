import SlabHeat3D.HeatRefinement

/-! Second moment of the fixed-horizon localized stochastic heat, as an
ordinary time integral of the actual signed heat weights squared. -/
namespace SlabHeat3D
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ProbabilityTheory BigOperators Topology
noncomputable section

private theorem uniform_riemann (T : ℝ≥0) {F : ℝ → ℝ} (hc : Continuous F) :
    Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N,
      ((uniformHeatGrid T N (k+1):ℝ)-(uniformHeatGrid T N k:ℝ)) * F (uniformHeatGrid T N k))
        atTop (𝓝 (∫ x in (0:ℝ)..(T:ℝ), F x)) := by
  apply Metric.tendsto_atTop.mpr
  intro e he
  let b := e/((T:ℝ)+1)
  have hb : 0 < b := by dsimp [b]; positivity
  have heq : b*((T:ℝ)+1) = e := by dsimp [b]; field_simp [show (T:ℝ)+1 ≠ 0 by positivity]
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a:=(0:ℝ)) (b:=(T:ℝ))).uniformContinuousOn_of_continuous hc.continuousOn) b hb
  obtain ⟨K,hK⟩ := eventually_atTop.mp ((tendsto_const_div_atTop_nhds_zero_nat (T:ℝ)).eventually_lt_const hδ)
  refine ⟨max K 1,?_⟩
  intro N hN
  let u := fun k => (uniformHeatGrid T N k : ℝ)
  have hn : 0 < N := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right ..).trans hN)
  have hnr : (N:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hu0 : u 0 = 0 := by simp [u,uniformHeatGrid]
  have huN : u N = T := by simp [u,uniformHeatGrid]; field_simp
  have hmono : Monotone u := fun i j h => by exact_mod_cast (uniformHeatGrid T N).monotone h
  have hlen (k) : u (k+1)-u k = (T:ℝ)/N := by simp [u,uniformHeatGrid]; ring
  let S := fun k => (u (k+1)-u k)*F (u k)
  let J := fun k => ∫ x in u k..u (k+1), F x
  have hJ : (∑ k ∈ Finset.range N, J k) = ∫ x in (0:ℝ)..(T:ℝ), F x := by
    simpa only [hu0,huN,J] using (intervalIntegral.sum_integral_adjacent_intervals (a:=u) (n:=N)
      (fun k _ => hc.intervalIntegrable (μ:=volume) (u k) (u (k+1))))
  have hcell (k) (hk : k < N) : |S k-J k| ≤ b*(u (k+1)-u k) := by
    have hku := hmono (Nat.le_succ k)
    have hcell' : S k-J k = ∫ x in u k..u (k+1), F (u k)-F x := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const (hc.intervalIntegrable ..),intervalIntegral.integral_const]
      rfl
    rw [hcell',← Real.norm_eq_abs]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a:=u k) (b:=u (k+1))
      (f:=fun x => F (u k)-F x) (C:=b) (by
        intro x hx
        rw [uIoc_of_le hku] at hx
        have hu₁ : u k ∈ Icc (0:ℝ) T := ⟨(hu0 ▸ hmono (Nat.zero_le k)),huN ▸ hmono hk.le⟩
        have hu₂ : x ∈ Icc (0:ℝ) T := ⟨hu₁.1.trans hx.1.le,hx.2.trans (huN ▸ hmono hk)⟩
        have hδ' := hK N ((le_max_left ..).trans hN)
        have hdist : dist (u k) x < δ := by
          rw [Real.dist_eq,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hx.1.le)]
          linarith [hlen k,hx.2]
        exact (hu (u k) hu₁ x hu₂ hdist).le)
    rwa [abs_of_nonneg (sub_nonneg.mpr hku)] at hbd
  change dist (∑ k ∈ Finset.range N, S k) _ < e
  rw [Real.dist_eq,← hJ,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans_lt
  apply (Finset.sum_le_sum (fun k hk => hcell k (Finset.mem_range.mp hk))).trans_lt
  rw [← Finset.mul_sum,Finset.sum_range_sub,huN,hu0,sub_zero]
  linarith

variable {n M : ℕ} [NeZero M]
variable {ν g ε : ℝ} (hν : 0 < ν) (hg : 0 ≤ g) (hε : 0 ≤ ε)
local notation "P" => preparedLaw n M ν g ε
include hν hg hε

def boundedHeatPower (n M : ℕ) [NeZero M] (ν g ε d : ℝ) (R : ℝ≥0) (s : ℝ≥0) : ℝ :=
  ∫ z, ∑ i, (boundedHeatWeight R ν g ε d s i z)^2 ∂preparedLaw n M ν g ε

theorem boundedHeatPower_continuous (R : ℝ≥0) (d : ℝ) :
    Continuous (boundedHeatPower n M ν g ε d R) := by
  letI := prepared_probability (n:=n) (M:=M) hν hg hε
  let A := fun (s : ℝ≥0) (i : BathPort M) => boundedHeatWeight (n:=n) R ν g ε d s i
  let C := fun (i : BathPort M) => |signedHeatFactor d i| * (R:ℝ)
  have hbd (s i z) : |A s i z| ≤ C i := by
    change |signedHeatFactor d i * _| ≤ _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨le_max_left ..,
      max_le (by linarith [R.coe_nonneg]) (min_le_left ..)⟩) (abs_nonneg _)
  apply continuous_of_dominated (bound:=fun _ => ∑ i, (C i)^2)
  · intro s
    apply Measurable.aestronglyMeasurable
    apply Finset.measurable_sum
    intro i _
    exact ((boundedHeatWeight_measurable hν hg hε R d s i).mono ((bathFiltration n M).le s) le_rfl).pow_const 2
  · intro s; filter_upwards with z
    change ‖∑ i, (A s i z)^2‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    apply Finset.sum_le_sum
    intro i _
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hbd s i z) 2
  · exact integrable_const _
  · filter_upwards with z
    exact continuous_finset_sum _ (fun i _ => (heatWeight_time_continuous hν hg hε R d i z).pow 2)

omit hν hg hε in
private theorem lp_norm_sq (X : Lp ℝ 2 P) : ‖X‖^2 = ∫ z, (X z)^2 ∂P := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]

theorem boundedHeatIntegral_isometry (R T : ℝ≥0) (d : ℝ) :
    (∫ z, (boundedHeatIntegral hν hg hε R T d z)^2 ∂P) =
      ∫ x in (0:ℝ)..(T:ℝ), boundedHeatPower n M ν g ε d R x.toNNReal := by
  let H := uniformHeatL2 (n:=n) (M:=M) hν hg hε R T d
  let F := fun (x : ℝ) => boundedHeatPower n M ν g ε d R x.toNNReal
  have hm (N : ℕ) : ‖H N‖^2 = ∑ k ∈ Finset.range N,
      ((uniformHeatGrid T N (k+1):ℝ)-(uniformHeatGrid T N k:ℝ))* F (uniformHeatGrid T N k) := by
    have he : ⇑(H N) =ᵐ[P] uniformHeatSum ν g ε d R T N := (uniformHeatSum_L2 hν hg hε R T d N).coeFn_toLp
    rw [lp_norm_sq]
    have heq : (fun z => H N z ^ 2) =ᵐ[P] (fun z => uniformHeatSum ν g ε d R T N z ^ 2) := he.pow_const 2
    rw [integral_congr_ae heq]
    have hi := boundedGridHeat_isometry (n:=n) (M:=M) hν hg hε (uniformHeatGrid T N) R d N
    apply hi.trans
    apply Finset.sum_congr rfl; intro k _
    rw [integral_const_mul,NNReal.coe_sub ((uniformHeatGrid T N).monotone (Nat.le_succ k))]
    simp [F,boundedHeatPower]
  have hr := uniform_riemann T ((boundedHeatPower_continuous (n:=n) (M:=M) hν hg hε R d).comp continuous_real_toNNReal)
  rw [← lp_norm_sq]
  apply tendsto_nhds_unique ((uniformHeatL2_tendsto hν hg hε R T d).norm.pow 2)
  exact hr.congr (fun N => (hm N).symm)

end
end SlabHeat3D
