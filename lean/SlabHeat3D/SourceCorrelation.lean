import SlabHeat3D.HeatFluctuation

/-! The integrated source variance as a time correlation of the original equilibrium slab. -/
namespace SlabHeat3D
open MeasureTheory ProbabilityTheory Filter Set Function
open scoped ENNReal NNReal BigOperators Topology
noncomputable section
variable {n M : ℕ} [NeZero M]

/-- The microscopic source evaluated on the equilibrium trajectory. -/
def equilibriumSourceAt (ν g ε : ℝ) (t : ℝ) (z : PreparedSample n M) := sigma (microPath ν g ε 0 z t).2

/-- The actual source correlation in the Gibbs-prepared equilibrium dynamics. -/
def sourceCorrelation (n M : ℕ) [NeZero M] (ν g ε : ℝ) (t : ℝ) :=
  ∫ z, equilibriumSourceAt ν g ε 0 z * equilibriumSourceAt ν g ε t z ∂preparedLaw n M ν g ε

/-- Continuity of the physical source on slab phase space. -/
theorem sigma_phase_continuous : Continuous (fun x : Phase n M => sigma x.2) := by
  unfold sigma; fun_prop

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
local notation "P" => preparedLaw n M ν g ε
include hν hg hε

/-- Joint time and sample measurability of the physical equilibrium source. -/
theorem equilibriumSourceAt_measurable : Measurable (uncurry (equilibriumSourceAt (n:=n) (M:=M) ν g ε)) := by
  apply measurable_uncurry_of_continuous_of_measurable
  · intro z; exact sigma_phase_continuous.comp ((preparedState_continuous hν hg hε 0 z).comp continuous_real_toNNReal)
  · intro t; exact sigma_phase_continuous.measurable.comp (((preparedState_progMeasurable hν hg hε 0).stronglyAdapted.adapted t.toNNReal).mono
      ((bathFiltration n M).le _) le_rfl)

private theorem gibbs_source_L2 : MemLp (fun x : Phase n M => sigma x.2) 2 (gibbs n M ν g ε) := by
  let μ := gibbs n M ν g ε
  letI : IsProbabilityMeasure μ := gibbs_probability hν hg hε
  have hp (i : Site n M) : MemLp (fun x : Phase n M => x.2 i) 4 μ := by
    have h := gibbs_momentum_law hν hg hε i
    have mp : MeasurePreserving (fun x : Phase n M => x.2 i) μ (gaussianReal 0 1) :=
      ⟨(measurable_pi_apply i).comp measurable_snd,h.map_eq⟩
    exact (memLp_id_gaussianReal' (μ:=0) (v:=1) 4 (by norm_num)).comp_measurePreserving mp
  letI : ENNReal.HolderTriple 4 4 2 := by
    constructor; apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp; norm_num [ENNReal.toReal_add]
  have hs (i : Site n M) : MemLp (fun x : Phase n M => (x.2 i)^2-1) 2 μ := by
    have h : MemLp (fun x : Phase n M => x.2 i*x.2 i) 2 μ := (hp i).mul (hp i)
    simpa only [sq] using h.sub (memLp_const (1:ℝ))
  have hl := memLp_finset_sum' (Finset.univ : Finset (Face M)) (fun i _ => hs (left i))
  have hr := memLp_finset_sum' (Finset.univ : Finset (Face M)) (fun i _ => hs (right i))
  refine (memLp_congr_ae (ae_of_all _ fun x => ?_)).mp ((hl.sub hr).const_smul (2:ℝ)⁻¹)
  simp [sigma,div_eq_inv_mul,Finset.sum_apply]

/-- Each fixed-time equilibrium state pushes the prepared probability onto the Gibbs probability. -/
theorem equilibrium_state_measurePreserving (hn : 0<n) (t : ℝ≥0) :
    MeasurePreserving (preparedState ν g ε 0 t) P (gibbs n M ν g ε) :=
  ⟨((preparedState_progMeasurable hν hg hε 0).stronglyAdapted.adapted t).mono
    ((bathFiltration n M).le t) le_rfl,(preparedState_equilibrium_law (M:=M) hn hν hg hε t).map_eq⟩

/-- Square integrability of the actual source at every fixed time. -/
theorem equilibrium_source_memLp (hn : 0<n) (t : ℝ) : MemLp (equilibriumSourceAt ν g ε t) 2 P := by
  exact (gibbs_source_L2 hν hg hε).comp_measurePreserving (equilibrium_state_measurePreserving hν hg hε hn t.toNNReal)

/-- The source second moment at every time is its static Gibbs second moment. -/
theorem equilibrium_source_power (hn : 0<n) (t : ℝ) :
    (∫ z, (equilibriumSourceAt ν g ε t z)^2 ∂P) = ∫ x : Phase n M, (sigma x.2)^2 ∂gibbs n M ν g ε :=
  (preparedState_equilibrium_law (M:=M) hn hν hg hε t.toNNReal).integral_comp (sigma_phase_continuous.pow 2).aestronglyMeasurable

private theorem product_bound (hn : 0<n) (s t : ℝ) :
    (∫ z, ‖equilibriumSourceAt ν g ε s z * equilibriumSourceAt ν g ε t z‖ ∂P) ≤
      ∫ x : Phase n M, (sigma x.2)^2 ∂gibbs n M ν g ε := by
  let A := equilibriumSourceAt (n:=n) (M:=M) ν g ε s
  let B := equilibriumSourceAt (n:=n) (M:=M) ν g ε t
  have hA := equilibrium_source_memLp (M:=M) hν hg hε hn s
  have hB := equilibrium_source_memLp (M:=M) hν hg hε hn t
  have hp : Integrable (A*B) P := hA.integrable_mul hB
  have h := integral_mono hp.norm ((hA.integrable_sq.add hB.integrable_sq).div_const 2)
    (fun z => show ‖A z*B z‖ ≤ (A z^2+B z^2)/2 by
      rw [Real.norm_eq_abs,abs_mul]; nlinarith [sq_nonneg (|A z|-|B z|),sq_abs (A z),sq_abs (B z)])
  simpa only [Pi.mul_apply,Pi.add_apply,integral_div,integral_add hA.integrable_sq hB.integrable_sq,A,B,
    equilibrium_source_power hν hg hε hn,add_self_div_two] using h

private theorem lag_covariance (hn : 0<n) {s t : ℝ} (hs : 0≤s) (ht : 0≤t) :
    (∫ z, equilibriumSourceAt ν g ε s z * equilibriumSourceAt ν g ε t z ∂P) =
      sourceCorrelation n M ν g ε |t-s| := by
  have one {a b : ℝ} (ha : 0≤a) (hab : a≤b) :
      (∫ z, equilibriumSourceAt ν g ε a z * equilibriumSourceAt ν g ε b z ∂P) = sourceCorrelation n M ν g ε (b-a) := by
    have he := equilibrium_lag_pair (M:=M) hν hg hε hn a.toNNReal (b-a).toNNReal
    let f := fun v : Phase n M × Phase n M => sigma v.1.2*sigma v.2.2
    have hf : Measurable f := (sigma_phase_continuous.measurable.comp measurable_fst).mul (sigma_phase_continuous.measurable.comp measurable_snd)
    have hh := (he.comp hf).integral_eq
    have hab' : a.toNNReal + (b-a).toNNReal = b.toNNReal := by
      apply NNReal.eq
      simp [Real.toNNReal_of_nonneg ha,Real.toNNReal_of_nonneg (sub_nonneg.mpr hab),Real.toNNReal_of_nonneg (ha.trans hab)]
    change (∫ z, sigma (preparedState ν g ε 0 a.toNNReal z).2 * sigma (preparedState ν g ε 0 (a.toNNReal+(b-a).toNNReal) z).2 ∂P) = _ at hh
    rw [hab'] at hh; simpa only [sourceCorrelation,equilibriumSourceAt,microPath,Real.toNNReal_zero] using hh
  rcases le_total s t with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]; exact one hs h
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
    simpa only [mul_comm] using one ht h

private theorem correlation_meas : Measurable (sourceCorrelation n M ν g ε) := by
  letI : IsProbabilityMeasure P := prepared_probability hν hg hε
  have hm := equilibriumSourceAt_measurable (n:=n) (M:=M) hν hg hε
  exact ((hm.comp (measurable_const.prodMk measurable_snd)).mul hm).stronglyMeasurable.integral_prod_right'.measurable

omit hν hg hε in
private theorem source_pair_meas {Ω : Type*} [MeasurableSpace Ω] (f : ℝ → Ω → ℝ) (hf : Measurable (uncurry f)) :
    Measurable (uncurry (fun (p : ℝ × ℝ) (z : Ω) => f p.1 z * f p.2 z)) := by
  have ha : Measurable (fun w : (ℝ × ℝ) × Ω => (w.1.1,w.2)) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hb : Measurable (fun w : (ℝ × ℝ) × Ω => (w.1.2,w.2)) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  exact (hf.comp ha).mul (hf.comp hb)

/-- Expand the square of the same original integrated source under the true
equilibrium probability. The two-time kernel is evaluated at the physical lag. -/
theorem equilibrium_source_square (hn : 0<n) (T : ℝ≥0) :
    (∫ z, (recordS T (microPath ν g ε 0 z))^2 ∂P) =
      ∫ s in (0:ℝ)..T, ∫ t in (0:ℝ)..T, sourceCorrelation n M ν g ε |t-s| := by
  letI : IsProbabilityMeasure P := prepared_probability hν hg hε
  let L := (volume : Measure ℝ).restrict (Ioc 0 (T:ℝ))
  letI : IsFiniteMeasure L := by dsimp [L]; infer_instance
  let K := fun p : ℝ × ℝ => fun z : PreparedSample n M => equilibriumSourceAt ν g ε p.1 z * equilibriumSourceAt ν g ε p.2 z
  have hm := equilibriumSourceAt_measurable (n:=n) (M:=M) hν hg hε
  have hk : Measurable (uncurry K) := source_pair_meas (equilibriumSourceAt ν g ε) hm
  have hp (s t : ℝ) : Integrable (fun z => K (s,t) z) P := (equilibrium_source_memLp (n:=n) (M:=M) hν hg hε hn s).integrable_mul (equilibrium_source_memLp (n:=n) (M:=M) hν hg hε hn t)
  have hi : Integrable (uncurry K) ((L.prod L).prod P) := by
    apply (integrable_prod_iff hk.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ (fun p => hp p.1 p.2),?_⟩
    apply Integrable.mono' (integrable_const (∫ x : Phase n M, (sigma x.2)^2 ∂gibbs n M ν g ε))
      hk.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    filter_upwards with p
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact product_bound hν hg hε hn p.1 p.2
  have hS (z : PreparedSample n M) : (recordS T (microPath ν g ε 0 z))^2 =
      ∫ p, K p z ∂L.prod L := by
    unfold recordS
    rw [intervalIntegral.integral_of_le T.coe_nonneg,sq]
    exact (integral_prod_mul (μ:=L) (ν:=L) (fun s => equilibriumSourceAt ν g ε s z) (fun s => equilibriumSourceAt ν g ε s z)).symm
  calc
    _ = ∫ z, ∫ p, K p z ∂L.prod L ∂P := integral_congr_ae (ae_of_all _ hS)
    _ = ∫ p, ∫ z, K p z ∂P ∂L.prod L := (integral_integral_swap (f:=K) hi).symm
    _ = ∫ s, ∫ t, ∫ z, K (s,t) z ∂P ∂L ∂L := integral_prod _ hi.integral_prod_left
    _ = _ := by
      simp_rw [intervalIntegral.integral_of_le T.coe_nonneg]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=(T:ℝ)))] with s hs
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=(T:ℝ)))] with t ht
      exact lag_covariance hν hg hε hn hs.1.le ht.1.le

omit hν hg hε in
private theorem lag_integral {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ u, ‖f u‖ ≤ C)
    {T : ℝ} (hT : 0 ≤ T) :
    (∫ s in (0:ℝ)..T, ∫ t in (0:ℝ)..T, f |t-s|) = 2*∫ u in (0:ℝ)..T, (T-u)*f u := by
  have ii {k : ℝ → ℝ} (hk : Measurable k) (hb : ∀ x, ‖k x‖ ≤ C) (a b : ℝ) :
      IntervalIntegrable k volume a b := by
    constructor <;> apply Integrable.mono' (integrable_const C) hk.aestronglyMeasurable <;> exact ae_of_all _ hb
  let G := fun s : ℝ => ∫ u in (0:ℝ)..s, f u
  have hg : Continuous G := intervalIntegral.continuous_primitive (ii hf hC) 0
  have inner (s : ℝ) (hs : s ∈ Icc 0 T) :
      (∫ t in (0:ℝ)..T, f |t-s|) = G s + G (T-s) := by
    let k := fun t : ℝ => f |t-s|
    have ik := ii (k:=k) (hf.comp ((measurable_id.sub measurable_const).abs)) (fun t => hC |t-s|)
    change (∫ t in (0:ℝ)..T, k t) = _
    rw [← intervalIntegral.integral_add_adjacent_intervals (ik 0 s) (ik s T)]
    have e₁ : (∫ t in (0:ℝ)..s, k t) = ∫ t in (0:ℝ)..s, f (s-t) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hs.1]; intro t ht; dsimp [k]; rw [abs_of_nonpos (sub_nonpos.mpr ht.2),neg_sub]
    have e₂ : (∫ t in s..T, k t) = ∫ t in s..T, f (t-s) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hs.2]; intro t ht; dsimp [k]; rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
    rw [e₁,e₂,intervalIntegral.integral_comp_sub_left f,intervalIntegral.integral_comp_sub_right f]
    simp [G]
  have e : (∫ s in (0:ℝ)..T, ∫ t in (0:ℝ)..T, f |t-s|) = 2*∫ s in (0:ℝ)..T, G s := by
    calc
      _ = ∫ s in (0:ℝ)..T, G s + G (T-s) := intervalIntegral.integral_congr (by
        rw [uIcc_of_le hT]; exact inner)
      _ = _ := by
        have hr : Continuous (fun s : ℝ => G (T-s)) := hg.comp (continuous_const.sub continuous_id)
        rw [intervalIntegral.integral_add (hg.intervalIntegrable 0 T) (hr.intervalIntegrable 0 T),
          intervalIntegral.integral_comp_sub_left G]; simp; ring
  rw [e]; congr 1
  let L := (volume : Measure ℝ).restrict (Ioc 0 T)
  letI : IsFiniteMeasure L := by dsimp [L]; infer_instance
  let Z := fun r a : ℝ => if a ≤ r then f a else 0
  have hz : Measurable (uncurry Z) :=
    (hf.comp measurable_snd).ite (measurableSet_le measurable_snd measurable_fst) measurable_const
  have iz : Integrable (uncurry Z) (L.prod L) := by
    apply Integrable.mono' (integrable_const C) hz.aestronglyMeasurable
    apply ae_of_all; intro p; dsimp [Z,uncurry]; split
    · exact hC _
    · simpa using (norm_nonneg (f 0)).trans (hC 0)
  have aem : ∀ᵐ r ∂L, r ∈ Ioc 0 T := ae_restrict_mem measurableSet_Ioc
  have left : (∫ r, G r ∂L) = ∫ r, ∫ a, Z r a ∂L ∂L := by
    apply integral_congr_ae
    filter_upwards [aem] with r hr
    change (∫ a in (0:ℝ)..r, f a) = ∫ a, (Iic r).indicator f a ∂L
    rw [intervalIntegral.integral_of_le hr.1.le,integral_indicator measurableSet_Iic]
    have E : Iic r ∩ Ioc 0 T = Ioc 0 r := by ext x; simp only [mem_inter_iff,mem_Iic,mem_Ioc]; exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans hr.2⟩⟩
    simp only [L,Measure.restrict_restrict measurableSet_Iic,E]
  have right : (∫ a, ∫ r, Z r a ∂L ∂L) = ∫ a, (T-a)*f a ∂L := by
    apply integral_congr_ae
    filter_upwards [aem] with a ha
    change (∫ r, (Ici a).indicator (fun _ => f a) r ∂L) = _
    rw [integral_indicator measurableSet_Ici]
    have E : Ici a ∩ Ioc 0 T = Icc a T := by ext x; simp only [mem_inter_iff,mem_Ici,mem_Ioc,mem_Icc]; exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,ha.1.trans_le h.1,h.2⟩⟩
    simp only [L,Measure.restrict_restrict measurableSet_Ici,E,setIntegral_const,Real.volume_real_Icc_of_le ha.2,smul_eq_mul]
  simp only [intervalIntegral.integral_of_le hT]
  exact left.trans ((integral_integral_swap iz).trans right)

/-- The integrated physical source has the triangular time-correlation weight. -/
theorem equilibrium_source_triangle (hn : 0<n) (T : ℝ≥0) :
    (∫ z, (recordS T (microPath ν g ε 0 z))^2 ∂P) =
      2*∫ u in (0:ℝ)..T, ((T:ℝ)-u)*sourceCorrelation n M ν g ε u := by
  rw [equilibrium_source_square hν hg hε hn T]
  exact lag_integral (correlation_meas hν hg hε) (fun u =>
    (norm_integral_le_integral_norm _).trans (product_bound hν hg hε hn 0 u)) T.coe_nonneg

/-- The fluctuation side of the finite-record identity at the paper's original
area and time normalizations, written in terms of the actual process correlation. -/
theorem equilibrium_V_correlation (hn : 0<n) {T : ℝ≥0} (hT : 0<T) :
    let Q := fun z : PreparedSample n M => recordQ ν g ε T (microPath ν g ε 0 z)
    (∫ z, (Q z)^2 ∂P)/(2*area M*(T:ℝ)) =
      1/2 - (1/area M)*∫ u in (0:ℝ)..T, (1-u/(T:ℝ))*sourceCorrelation n M ν g ε u := by
  have hv := (equilibrium_V_bounds (M:=M) hν hg hε hn hT).1
  dsimp only at hv ⊢
  rw [hv,equilibrium_source_triangle hν hg hε hn T]
  have ht : (T:ℝ) ≠ 0 := ne_of_gt hT
  have hM : area M ≠ 0 := by unfold area; have := NeZero.pos M; positivity
  have he : (∫ u in (0:ℝ)..T, ((T:ℝ)-u)*sourceCorrelation n M ν g ε u) =
      (T:ℝ)*∫ u in (0:ℝ)..T, (1-u/(T:ℝ))*sourceCorrelation n M ν g ε u := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr; intro u _
    field_simp
  rw [he]
  field_simp

/-- Average the original equilibrium trajectory from a fixed initial state over its two physical baths. -/
def equilibriumTransition (ν g ε : ℝ) (u : ℝ) (f : Phase n M → ℝ) (x : Phase n M) :=
  ∫ ω, f (microPath ν g ε 0 (x,ω) u) ∂bathLaw M

/-- The Gibbs transition pairing with an arbitrary square-integrable observable. -/
theorem equilibrium_source_transition_pairing (hn : 0<n) (t : ℝ) (f : Phase n M → ℝ) (h2 : MemLp f 2 (gibbs n M ν g ε)) :
    (∫ z, equilibriumSourceAt ν g ε 0 z * f (microPath ν g ε 0 z t) ∂P) =
    ∫ x, sigma x.2 * equilibriumTransition ν g ε t f x ∂(gibbs n M ν g ε) := by
  letI : IsProbabilityMeasure (gibbs n M ν g ε) := gibbs_probability hν hg hε
  have hb := h2.comp_measurePreserving (equilibrium_state_measurePreserving hν hg hε hn t.toNNReal)
  have hi := (equilibrium_source_memLp (M:=M) hν hg hε hn 0).integrable_mul hb
  let F := fun z : PreparedSample n M => equilibriumSourceAt ν g ε 0 z * f (microPath ν g ε 0 z t)
  change Integrable F ((gibbs n M ν g ε).prod (bathLaw M)) at hi
  change (∫ z, F z ∂(gibbs n M ν g ε).prod (bathLaw M)) = _
  rw [integral_prod F hi]
  apply integral_congr_ae; filter_upwards with x
  simp only [F,equilibriumSourceAt,microPath,Real.toNNReal_zero,preparedState_zero hν hg hε,integral_const_mul]; rfl

/-- The microscopic correlation equals the Gibbs pairing with the actual transition expectation. -/
theorem sourceCorrelation_transition (hn : 0<n) (u : ℝ) :
    sourceCorrelation n M ν g ε u =
      ∫ x, sigma x.2 * equilibriumTransition ν g ε u (fun y => sigma y.2) x ∂gibbs n M ν g ε :=
  equilibrium_source_transition_pairing hν hg hε hn u (fun x => sigma x.2) (gibbs_source_L2 hν hg hε)

/-- Exact finite-record fluctuation formula for the original transition expectation. -/
theorem equilibrium_V_transition (hn : 0<n) {T : ℝ≥0} (hT : 0<T) :
    let Q := fun z : PreparedSample n M => recordQ ν g ε T (microPath ν g ε 0 z)
    (∫ z, (Q z)^2 ∂P)/(2*area M*(T:ℝ)) = 1/2 - (1/area M)*∫ u in (0:ℝ)..T,
      (1-u/(T:ℝ))*(∫ x, sigma x.2 * equilibriumTransition ν g ε u (fun y => sigma y.2) x ∂gibbs n M ν g ε) := by
  simpa only [sourceCorrelation_transition hν hg hε hn] using equilibrium_V_correlation (M:=M) hν hg hε hn hT

end
end SlabHeat3D
