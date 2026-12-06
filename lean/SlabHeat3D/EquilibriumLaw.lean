import SlabHeat3D.SplitMesh

/-! Probability laws of the split mesh driven by the original Brownian record. -/
namespace SlabHeat3D
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators Topology
noncomputable section
variable {n M : ℕ} [NeZero M]

theorem splitCell_measurable (ν g ε : ℝ) (h : ℝ≥0) :
    Measurable (splitCell (n:=n) (M:=M) ν g ε h) := by
  have hV := (verletStep_continuous (n:=n) (M:=M) ν g ε ((h:ℝ)/2)).measurable
  exact measurable_fst.prodMk (hV.comp ((reservoirMidpoint_measurable h).comp
    ((hV.comp measurable_fst).prodMk measurable_snd)))

theorem endpointEnergyDefect_continuous (ν g ε a : ℝ) :
    Continuous (endpointEnergyDefect (n:=n) (M:=M) ν g ε a) := by
  have hJ : Continuous (momentumReverse (n:=n) (M:=M)) := continuous_fst.prodMk continuous_snd.neg
  have hV := verletStep_continuous (n:=n) (M:=M) ν g ε a
  have hB : Continuous (verletBack (n:=n) (M:=M) ν g ε a) := hJ.comp (hV.comp hJ)
  have hE := (smooth_energy (n:=n) (M:=M) ν g ε).continuous
  exact ((hE.comp (hV.comp continuous_fst)).sub (hE.comp continuous_fst)).add
    ((hE.comp continuous_snd).sub (hE.comp (hB.comp continuous_snd)))

def expWeight (r : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp r)

theorem expWeight_continuous : Continuous expWeight := ENNReal.continuous_ofReal.comp Real.continuous_exp

theorem expWeight_add (x y : ℝ) : expWeight (x+y) = expWeight x * expWeight y := by
  simp [expWeight,Real.exp_add,ENNReal.ofReal_mul (Real.exp_nonneg _)]

theorem expWeight_cancel (x : ℝ) : expWeight x * expWeight (-x) = 1 := by
  rw [← expWeight_add]; simp [expWeight]

/-- In a full split step, weighting by the reciprocal of the forward/reversed
density restores the Gibbs final marginal exactly, at every positive mesh. -/
theorem splitCell_tilted_marginal (hn : 0<n) {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
    (h : ℝ≥0) {f : Phase n M → ℝ≥0∞} (hf : Measurable f) :
    let S := splitCell (n:=n) (M:=M) ν g ε h
    (∫⁻ z, expWeight (-endpointEnergyDefect ν g ε ((h:ℝ)/2) (S z)) * f (S z).2
      ∂(gibbs n M ν g ε).prod (reservoirNormals M)) = ∫⁻ x, f x ∂gibbs n M ν g ε := by
  let S := splitCell (n:=n) (M:=M) ν g ε h
  let D := endpointEnergyDefect (n:=n) (M:=M) ν g ε ((h:ℝ)/2)
  let μ := gibbs n M ν g ε
  let Γ := reservoirNormals M
  letI : IsProbabilityMeasure Γ := by dsimp [Γ,reservoirNormals]; infer_instance
  let P := μ.prod Γ
  have hS := splitCell_measurable (n:=n) (M:=M) ν g ε h
  have hd := (endpointEnergyDefect_continuous (n:=n) (M:=M) ν g ε ((h:ℝ)/2))
  have hJ := (momentumReverse_gibbs (n:=n) (M:=M) ν g ε)
  have hR : Measurable (reversePair (n:=n) (M:=M)) := (hJ.measurable.comp measurable_snd).prodMk
    (hJ.measurable.comp measurable_fst)
  let G := fun xy : Phase n M × Phase n M => expWeight (-D xy)*f xy.2
  have hG : Measurable G := (expWeight_continuous.comp hd.neg).measurable.mul (hf.comp measurable_snd)
  have H := splitCell_balance_density (M:=M) hn hν hg hε h
  change P.map S = (P.map (reversePair ∘ S)).withDensity (fun xy => expWeight (D xy)) at H
  change (∫⁻ z, G (S z) ∂P) = ∫⁻ x, f x ∂μ
  rw [← lintegral_map hG hS,H,lintegral_withDensity_eq_lintegral_mul _ (f:=fun xy => expWeight (D xy)) (expWeight_continuous.comp hd).measurable hG]
  simp only [Pi.mul_apply,G,← mul_assoc,expWeight_cancel,one_mul]
  rw [lintegral_map (f:=fun xy : Phase n M × Phase n M => f xy.2) (g:=reversePair ∘ S) (hf.comp measurable_snd) (hR.comp hS)]
  change (∫⁻ z, f (momentumReverse z.1) ∂μ.prod Γ) = ∫⁻ x, f x ∂μ
  exact ((hJ.comp (measurePreserving_fst (μ:=μ) (ν:=Γ))).lintegral_comp hf)

theorem prepared_fresh_integral {A : Type*} [MeasurableSpace A] {ν g ε : ℝ}
    (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (t : ℝ≥0) {h : ℝ≥0} (hh : 0<h)
    {X : PreparedSample n M → A} (hX : Measurable[bathFiltration n M t] X)
    {F : A × (BathPort M → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, F (X z,fun i => standardizedBath i t h z) ∂preparedLaw n M ν g ε) =
    ∫⁻ z, ∫⁻ u, F (X z,u) ∂reservoirNormals M ∂preparedLaw n M ν g ε := by
  let P := preparedLaw n M ν g ε
  let U := fun z : PreparedSample n M => fun i => standardizedBath i t h z
  letI := prepared_probability (n:=n) (M:=M) hν hg hε
  letI : IsProbabilityMeasure (reservoirNormals M) := by unfold reservoirNormals; infer_instance
  have hu := standardizedBath_vector_law (n:=n) (M:=M) hν hg hε t hh
  have hi : IndepFun X U P := future_indep_past hν hg hε t
    (F:=fun w : BathSample M => fun i => w i h / Real.sqrt (h:ℝ))
    (measurable_pi_lambda _ (fun i => (((measurable_pi_apply h).comp (measurable_pi_apply i)).div_const _))) hX
  have hx := hX.mono ((bathFiltration n M).le t) le_rfl
  have hm : Measurable U := measurable_pi_lambda _ (fun i => (bathIncrement_measurable i t h).div_const _)
  have hl := (indepFun_iff_map_prod_eq_prod_map_map hx.aemeasurable hm.aemeasurable).mp hi
  rw [hu.map_eq] at hl
  change (∫⁻ z, F (X z,U z) ∂P) = _
  rw [← lintegral_map hF (hx.prodMk hm),hl,lintegral_prod F hF.aemeasurable]
  exact lintegral_map (hF.lintegral_prod_right' (ν:=reservoirNormals M)) hx

private theorem obs_at (t : ℝ≥0) : Measurable[bathFiltration n M t] (observation t) :=
  measurable_iff_comap_le.mpr (le_iSup₂_of_le t le_rfl le_rfl)

private theorem noise_at (t h : ℝ≥0) : Measurable[bathFiltration n M (t+h)]
    (fun z : PreparedSample n M => fun i => standardizedBath i t h z) := by
  have ho := obs_at (n:=n) (M:=M) (t+h)
  have ht := (obs_at (n:=n) (M:=M) t).mono ((bathFiltration n M).mono (show t ≤ t+h from le_self_add)) le_rfl
  letI : MeasurableSpace (PreparedSample n M) := bathFiltration n M (t+h)
  exact measurable_pi_lambda _ fun i => (((measurable_pi_apply i).comp (measurable_snd.comp ho)).sub
    ((measurable_pi_apply i).comp (measurable_snd.comp ht))).div_const _

theorem splitMesh_adapted (ν g ε : ℝ) (h : ℝ≥0) (k : ℕ) :
    Measurable[bathFiltration n M ((k:ℝ≥0)*h)] (fun z : PreparedSample n M => splitMeshState ν g ε z h k) := by
  induction k with
  | zero =>
    have H (t : ℝ≥0) := measurable_fst.comp (obs_at (n:=n) (M:=M) t)
    exact H _
  | succ k ih =>
    rw [Nat.cast_succ,add_one_mul]
    exact (measurable_snd.comp (splitCell_measurable ν g ε h)).comp
      ((ih.mono ((bathFiltration n M).mono le_self_add) le_rfl).prodMk (noise_at _ _))

def meshDefect (ν g ε : ℝ) (h : ℝ≥0) (k : ℕ) (z : PreparedSample n M) : ℝ :=
  let A := splitMeshState ν g ε z h
  ∑ j ∈ Finset.range k, endpointEnergyDefect ν g ε ((h:ℝ)/2) (A j,A (j+1))

theorem meshDefect_adapted (ν g ε : ℝ) (h : ℝ≥0) (k : ℕ) :
    Measurable[bathFiltration n M ((k:ℝ≥0)*h)] (fun z => meshDefect ν g ε h k z) := by
  induction k with
  | zero =>
    simp only [meshDefect,Finset.range_zero, Finset.sum_empty]
    exact measurable_const
  | succ k ih =>
    have hle : (k:ℝ≥0)*h ≤ ((k+1:ℕ):ℝ≥0)*h := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (zero_le _)
    have hle' := (bathFiltration n M).mono hle
    have H := (ih.mono hle' le_rfl).add ((endpointEnergyDefect_continuous ν g ε ((h:ℝ)/2)).measurable.comp
      (((splitMesh_adapted ν g ε h k).mono hle' le_rfl).prodMk (splitMesh_adapted ν g ε h (k+1))))
    simpa only [meshDefect,Finset.sum_range_succ] using H
/-- On every finite grid of the original prepared Brownian sample, the
reciprocal density for the *whole past* exactly restores the Gibbs end law. -/
theorem splitMesh_tilted_marginal (hn : 0<n) {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
    {h : ℝ≥0} (hh : 0<h) (k : ℕ) {f : Phase n M → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, expWeight (-meshDefect ν g ε h k z) * f (splitMeshState ν g ε z h k)
      ∂preparedLaw n M ν g ε) = ∫⁻ x, f x ∂gibbs n M ν g ε := by
  let P := preparedLaw n M ν g ε
  let μ := gibbs n M ν g ε
  let Γ := reservoirNormals M
  letI : IsProbabilityMeasure Γ := by dsimp [Γ,reservoirNormals]; infer_instance
  induction k generalizing f with
  | zero =>
    simp only [meshDefect,Finset.range_zero,Finset.sum_empty,neg_zero,expWeight,Real.exp_zero,
      ENNReal.ofReal_one,one_mul,splitMeshState]
    have h0 : MeasurePreserving (Prod.fst : PreparedSample n M → Phase n M) P μ :=
      ⟨measurable_fst,prepared_initial_law.map_eq⟩
    exact h0.lintegral_comp hf
  | succ k ih =>
    let t := (k:ℝ≥0)*h
    let X := fun z : PreparedSample n M => splitMeshState ν g ε z h k
    let W := fun z : PreparedSample n M => expWeight (-meshDefect ν g ε h k z)
    let U := fun z : PreparedSample n M => fun i => standardizedBath i t h z
    let S := splitCell (n:=n) (M:=M) ν g ε h
    let D := endpointEnergyDefect (n:=n) (M:=M) ν g ε ((h:ℝ)/2)
    let F := fun p : Phase n M × (BathPort M → ℝ) => expWeight (-D (S p)) * f (S p).2
    have hs := splitCell_measurable (n:=n) (M:=M) ν g ε h
    have hd := endpointEnergyDefect_continuous (n:=n) (M:=M) ν g ε ((h:ℝ)/2)
    have hF : Measurable F := ((expWeight_continuous.comp hd.neg).measurable.comp hs).mul
      (hf.comp (measurable_snd.comp hs))
    let B := fun p : (ℝ≥0∞ × Phase n M) × (BathPort M → ℝ) => p.1.1 * F (p.1.2,p.2)
    have hB : Measurable B := (measurable_fst.comp measurable_fst).mul (hF.comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    have hpast : Measurable[bathFiltration n M t] (fun z => (W z,X z)) :=
      (expWeight_continuous.measurable.comp (meshDefect_adapted ν g ε h k).neg).prodMk (splitMesh_adapted ν g ε h k)
    have hnext (z : PreparedSample n M) :
        expWeight (-meshDefect ν g ε h (k+1) z) * f (splitMeshState ν g ε z h (k+1)) =
        B ((W z,X z),U z) := by
      simp only [meshDefect,Finset.sum_range_succ,neg_add,expWeight_add,mul_assoc]
      rfl
    simp_rw [hnext]
    calc
      (∫⁻ z, B ((W z,X z),U z) ∂P) = ∫⁻ z, ∫⁻ u, B ((W z,X z),u) ∂Γ ∂P :=
        prepared_fresh_integral hν hg hε t hh hpast hB
      _ = ∫⁻ z, W z * (∫⁻ u, F (X z,u) ∂Γ) ∂P := by
        apply lintegral_congr; intro z
        exact lintegral_const_mul _ (hF.comp (measurable_const.prodMk measurable_id))
      _ = ∫⁻ x, ∫⁻ u, F (x,u) ∂Γ ∂μ := ih (hF.lintegral_prod_right' (ν:=Γ))
      _ = ∫⁻ p, F p ∂μ.prod Γ := (lintegral_prod F hF.aemeasurable).symm
      _ = ∫⁻ x, f x ∂μ := splitCell_tilted_marginal hn hν hg hε h hf

/-- At equal bath temperatures the untruncated original slab, prepared once
at Gibbs equilibrium, has exactly the same Gibbs law at every time. -/
theorem preparedState_equilibrium_law (hn : 0<n) {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
    (T : ℝ≥0) : HasLaw (preparedState ν g ε 0 T) (gibbs n M ν g ε) (preparedLaw n M ν g ε) := by
  rcases eq_or_lt_of_le (zero_le T) with hT|hT
  · subst T; exact preparedState_initial_law hν hg hε 0
  let P := preparedLaw n M ν g ε
  let μ := gibbs n M ν g ε
  let X := preparedState (n:=n) (M:=M) ν g ε 0 T
  let A := fun (N : ℕ) (z : PreparedSample n M) => splitMeshState ν g ε z (T/N) N
  let W := fun (N : ℕ) (z : PreparedSample n M) => expWeight (-meshDefect ν g ε (T/N) N z)
  letI : IsProbabilityMeasure P := prepared_probability hν hg hε
  letI : IsProbabilityMeasure μ := gibbs_probability hν hg hε
  have hX : Measurable X := ((preparedState_progMeasurable hν hg hε 0).stronglyAdapted.adapted T).mono
    ((bathFiltration n M).le T) le_rfl
  have hA (N : ℕ) : Measurable (A N) := (splitMesh_adapted ν g ε (T/N) N).mono
    ((bathFiltration n M).le _) le_rfl
  have hW (N : ℕ) : Measurable (W N) := expWeight_continuous.measurable.comp
    ((meshDefect_adapted ν g ε (T/N) N).mono ((bathFiltration n M).le _) le_rfl).neg
  have hAX (z) : Tendsto (fun N => A N z) atTop (𝓝 (X z)) := by
    apply Metric.tendsto_nhds.mpr
    intro e he
    filter_upwards [splitMesh_converges hn hν hg hε z hT he,eventually_ge_atTop 1] with N hN hpos
    have hend : uniformHeatGrid T N N = T := by
      change (N:ℝ≥0)*(T/N)=T
      have hz : (N:ℝ≥0) ≠ 0 := by exact_mod_cast (show 0<N from hpos).ne'
      field_simp
    simpa only [A,X,hend] using hN N le_rfl
  have hW1 (z) : Tendsto (fun N => W N z) atTop (𝓝 1) := by
    have hd := splitMesh_defect_tendsto_zero hn hν hg hε z hT
    have he (N : ℕ) : ((T:ℝ)/N)/2 = (T:ℝ)/(2*N) := by ring
    have hd' : Tendsto (fun N : ℕ => meshDefect ν g ε (T/N) N z) atTop (𝓝 0) := by
      simpa only [meshDefect,NNReal.coe_div,NNReal.coe_natCast,he] using hd
    simpa only [W,neg_zero,expWeight,Real.exp_zero,ENNReal.ofReal_one] using
      (expWeight_continuous.continuousAt.tendsto.comp hd'.neg)
  have hopen (O : Set (Phase n M)) (hO : IsOpen O) : P.map X O ≤ μ O := by
    let f : Phase n M → ℝ≥0∞ := O.indicator 1
    have hf : Measurable f := measurable_const.indicator hO.measurableSet
    let G := fun (N : ℕ) (z : PreparedSample n M) => W N z * f (A N z)
    have hG (N : ℕ) : Measurable (G N) := (hW N).mul (hf.comp (hA N))
    have he : ∀ᶠ N : ℕ in atTop, (∫⁻ z, G N z ∂P) = μ O := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hh : 0<T/(N:ℝ≥0) := div_pos hT (by exact_mod_cast (show 0<N from hN))
      exact (splitMesh_tilted_marginal (M:=M) hn hν hg hε hh N hf).trans
        (lintegral_indicator_one hO.measurableSet)
    have hle (z) : f (X z) ≤ liminf (fun N => G N z) atTop := by
      by_cases hz : X z ∈ O
      · have hi := (hAX z).eventually (hO.mem_nhds hz)
        have heq : (fun N => G N z) =ᶠ[atTop] (fun N => W N z) := by
          filter_upwards [hi] with N hN
          simp [G,f,Set.indicator_of_mem hN]
        rw [liminf_congr heq,(hW1 z).liminf_eq]
        simp [f,Set.indicator_of_mem hz]
      · simp [f,Set.indicator_of_notMem hz]
    calc
      P.map X O = ∫⁻ x, f x ∂P.map X := (lintegral_indicator_one hO.measurableSet).symm
      _ = ∫⁻ z, f (X z) ∂P := lintegral_map hf hX
      _ ≤ ∫⁻ z, liminf (fun N => G N z) atTop ∂P := lintegral_mono hle
      _ ≤ liminf (fun N => ∫⁻ z, G N z ∂P) atTop := lintegral_liminf_le hG
      _ = μ O := (tendsto_const_nhds.congr' (Filter.EventuallyEq.symm he)).liminf_eq
  refine ⟨hX.aemeasurable,?_⟩
  haveI : IsProbabilityMeasure (P.map X) := Measure.isProbabilityMeasure_map hX.aemeasurable
  apply Measure.eq_of_le_of_isProbabilityMeasure (μ:=P.map X) (ν:=μ)
  apply Measure.le_iff.mpr
  intro s _
  rw [s.measure_eq_iInf_isOpen μ]
  exact le_iInf₂ fun O hs => le_iInf fun hO => (measure_mono hs).trans (hopen O hO)


end
end SlabHeat3D
