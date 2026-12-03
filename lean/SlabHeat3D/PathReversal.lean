import SlabHeat3D.SplitRecords
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Reversal in law on the full continuous fixed-time record of the original equilibrium slab. -/
namespace SlabHeat3D
open MeasureTheory ProbabilityTheory Filter Set Function TopologicalSpace
open scoped NNReal ENNReal BigOperators Topology BoundedContinuousFunction ProbabilityTheory
noncomputable section
variable {n M : ℕ} [NeZero M]

local instance : BorelSpace (ℕ → Phase n M) :=
  @Pi.borelSpace ℕ (fun _ => Phase n M) inferInstance (fun _ => inferInstance) (fun _ => inferInstance)
    (fun _ => inferInstance) (fun _ => inferInstance)

private abbrev I := Set.Icc (0:ℝ) 1

/-- Original continuous record on [0,T], parameterized by the unit interval. -/
def equilibriumPath {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (T : ℝ≥0) (z : PreparedSample n M) :
    C(Set.Icc (0:ℝ) 1,Phase n M) :=
  ⟨fun u => microPath ν g ε 0 z ((T:ℝ)*u.1),
    ((preparedState_continuous hν hg hε 0 z).comp continuous_real_toNNReal).comp
      (continuous_const.mul continuous_subtype_val)⟩

/-- Physical reversal acts on the entire continuous phase record. -/
def pathReverse (p : C(Set.Icc (0:ℝ) 1,Phase n M)) : C(Set.Icc (0:ℝ) 1,Phase n M) :=
  ⟨fun u => momentumReverse (p (unitInterval.symm u)),
    (continuous_fst.prodMk continuous_snd.neg).comp (p.continuous.comp unitInterval.continuous_symm)⟩

private def ix (m : ℕ) (u : I) : Fin (m+1) :=
  ⟨⌊(u:ℝ)*(m:ℝ)⌋₊,Nat.lt_succ_of_le (Nat.floor_le_of_le
    (by simpa using (mul_le_mul_of_nonneg_right u.2.2 (Nat.cast_nonneg m))))⟩

private theorem ix_frac (u : I) :
    Tendsto (fun m : ℕ => (((ix m u).val:ℕ):ℝ)/((m:ℝ)+1)) atTop (𝓝 (u:ℝ)) := by
  have H := ((tendsto_nat_floor_mul_div_atTop u.2.1).comp tendsto_natCast_atTop_atTop).mul
    (tendsto_natCast_div_add_atTop (1:ℝ))
  rw [mul_one] at H
  apply H.congr'
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hn : (m:ℝ) ≠ 0 := by exact_mod_cast (show 0<m from hm).ne'
  dsimp [ix]; field_simp

private theorem grid_fraction (T : ℝ≥0) (u : I) :
    Tendsto (fun m : ℕ => ((uniformHeatGrid T (m+1) (ix m u):ℝ≥0):ℝ)) atTop (𝓝 ((T:ℝ)*u.1)) := by
  apply (tendsto_const_nhds.mul (ix_frac u)).congr
  intro m; simp [uniformHeatGrid]; ring

private theorem grid_fraction_rev (T : ℝ≥0) (u : I) :
    Tendsto (fun m : ℕ => ((uniformHeatGrid T (m+1) (((ix m u).rev:ℕ)+1):ℝ≥0):ℝ)) atTop
      (𝓝 ((T:ℝ)*(1-u.1))) := by
  have H := (tendsto_const_nhds (x:=(T:ℝ))).sub (grid_fraction T u)
  rw [show (T:ℝ)-(T:ℝ)*u.1=(T:ℝ)*(1-u.1) by ring] at H
  apply H.congr
  intro m
  have hi : ((ix m u).rev:ℕ)+1+(ix m u:ℕ) = m+1 := by
    have hh := (ix m u).isLt
    rw [Fin.val_rev]; omega
  have hr : ((((ix m u).rev:ℕ):ℝ)+1)+((ix m u:ℕ):ℝ)=(m:ℝ)+1 := by exact_mod_cast hi
  change (T:ℝ) - ((ix m u:ℕ):ℝ)*((T:ℝ)/((m+1:ℕ):ℝ)) = ((((ix m u).rev:ℕ)+1:ℕ):ℝ)*((T:ℝ)/((m+1:ℕ):ℝ))
  push_cast; field_simp; nlinarith [congrArg (fun v : ℝ => (T:ℝ)*v) hr]

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
include hν hg hε
private theorem at_moving_grid (hn : 0<n) {T : ℝ≥0} (hT : 0<T) (z : PreparedSample n M)
    (k : ℕ → ℕ) (hk : ∀ m, k m ≤ m+1) (s : ℝ)
    (ht : Tendsto (fun m : ℕ => ((uniformHeatGrid T (m+1) (k m):ℝ≥0):ℝ)) atTop (𝓝 s)) :
    Tendsto (fun m : ℕ => splitMeshState ν g ε z (T/(m+1:ℕ)) (k m)) atTop (𝓝 (microPath ν g ε 0 z s)) := by
  have hc : Continuous (microPath ν g ε 0 z) := (preparedState_continuous hν hg hε 0 z).comp continuous_real_toNNReal
  apply Metric.tendsto_nhds.mpr; intro e he
  have hp := (tendsto_add_atTop_nat 1).eventually (splitMesh_converges hn hν hg hε z hT (half_pos he))
  have hq := Metric.tendsto_nhds.mp (hc.continuousAt.tendsto.comp ht) (e/2) (half_pos he)
  filter_upwards [hp,hq] with m hm hq
  have ha := hm (k m) (hk m)
  simp only [Function.comp_apply,microPath,Real.toNNReal_coe] at hq
  apply (dist_triangle _ (preparedState ν g ε 0 (uniformHeatGrid T (m+1) (k m)) z) _).trans_lt
  exact (add_lt_add ha hq).trans_eq (add_halves e)

private def readGrid (m : ℕ) (p : Fin (m+1) → Phase n M × Phase n M) (i : ℕ) : Phase n M :=
  (p (ix m (denseSeq I i))).1

private def tracePath (p : C(I,Phase n M)) (i : ℕ) := p (denseSeq I i)

theorem equilibriumPath_measurable {T : ℝ≥0} :
    Measurable (equilibriumPath (n:=n) (M:=M) hν hg hε T) := by
  apply (ProbabilityTheory.ContinuousMap.measurable_iff_eval _).mpr
  intro u
  exact ((preparedState_progMeasurable hν hg hε 0).stronglyAdapted.adapted _).mono ((bathFiltration n M).le _) le_rfl

omit hν hg hε in
theorem pathReverse_measurable : Measurable (pathReverse (n:=n) (M:=M)) := by
  apply (ProbabilityTheory.ContinuousMap.measurable_iff_eval _).mpr
  intro u
  have hj : Continuous (momentumReverse (n:=n) (M:=M)) := continuous_fst.prodMk continuous_snd.neg
  exact hj.measurable.comp (continuous_eval_const _).measurable

omit hν hg hε in
private theorem trace_embedding : MeasurableEmbedding (tracePath (n:=n) (M:=M)) := by
  have ht : Continuous (tracePath (n:=n) (M:=M)) := continuous_pi fun i => continuous_eval_const _
  apply ht.measurableEmbedding
  intro p q h
  apply DFunLike.ext'; exact (denseRange_denseSeq I).equalizer p.continuous q.continuous h

private theorem forward_trace_limit (hn : 0<n) {T : ℝ≥0} (hT : 0<T) (z : PreparedSample n M) :
    Tendsto (fun m : ℕ => readGrid m (splitEdges ν g ε (T/(m+1:ℕ)) (m+1) z)) atTop
      (𝓝 (tracePath (equilibriumPath hν hg hε T z))) := by
  apply tendsto_pi_nhds.mpr; intro i
  exact at_moving_grid hν hg hε hn hT z (fun m => ix m (denseSeq I i))
    (fun m => (ix m _).isLt.le) _ (grid_fraction T (denseSeq I i))

private theorem backward_trace_limit (hn : 0<n) {T : ℝ≥0} (hT : 0<T) (z : PreparedSample n M) :
    Tendsto (fun m : ℕ => readGrid m (reverseEdges (splitEdges ν g ε (T/(m+1:ℕ)) (m+1) z))) atTop
      (𝓝 (tracePath (pathReverse (equilibriumPath hν hg hε T z)))) := by
  apply tendsto_pi_nhds.mpr; intro i
  have hj : Continuous (momentumReverse (n:=n) (M:=M)) := continuous_fst.prodMk continuous_snd.neg
  exact hj.continuousAt.tendsto.comp (at_moving_grid hν hg hε hn hT z (fun m => ((ix m (denseSeq I i)).rev:ℕ)+1)
    (fun m => (ix m _).rev.isLt) _ (grid_fraction_rev T (denseSeq I i)))
omit hν hg hε in
private theorem weighted_test_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a b w : ℕ → Ω → ℝ≥0∞} {A B : Ω → ℝ≥0∞} {c : ℝ≥0}
    (ha : ∀ m, Measurable (a m)) (hb : ∀ m, Measurable (b m)) (hw : ∀ m, Measurable (w m))
    (hbound : ∀ m z, a m z ≤ c) (h₁ : ∀ z, Tendsto (fun m => a m z) atTop (𝓝 (A z)))
    (h₂ : ∀ z, Tendsto (fun m => b m z) atTop (𝓝 (B z))) (h₃ : ∀ z, Tendsto (fun m => w m z) atTop (𝓝 1))
    (hbal : ∀ m, (∫⁻ z, a m z ∂P) = ∫⁻ z, w m z*b m z ∂P) :
    (∫⁻ z, B z ∂P) ≤ ∫⁻ z, A z ∂P := by
  have hD := tendsto_lintegral_of_dominated_convergence (μ:=P) (fun _ => (c:ℝ≥0∞)) ha
    (fun m => ae_of_all _ (hbound m)) (by simp) (ae_of_all _ h₁)
  have hmul (z : Ω) : Tendsto (fun m => w m z*b m z) atTop (𝓝 (B z)) := by
    simpa only [one_mul] using ENNReal.Tendsto.mul (h₃ z) (Or.inl one_ne_zero) (h₂ z) (Or.inr ENNReal.one_ne_top)
  calc
    (∫⁻ z, B z ∂P) = ∫⁻ z, liminf (fun m => w m z*b m z) atTop ∂P :=
      lintegral_congr fun z => (hmul z).liminf_eq.symm
    _ ≤ liminf (fun m => ∫⁻ z, w m z*b m z ∂P) atTop := lintegral_liminf_le fun m => (hw m).mul (hb m)
    _ = ∫⁻ z, A z ∂P := (hD.congr fun m => hbal m).liminf_eq

private theorem trace_reversal (hn : 0<n) {T : ℝ≥0} (hT : 0<T) :
    let P := preparedLaw n M ν g ε
    let X := equilibriumPath (n:=n) (M:=M) hν hg hε T
    P.map (tracePath ∘ X) = P.map (tracePath ∘ pathReverse ∘ X) := by
  let P := preparedLaw n M ν g ε
  letI : IsProbabilityMeasure P := prepared_probability hν hg hε
  let X := equilibriumPath (n:=n) (M:=M) hν hg hε T
  let F := tracePath ∘ X
  let G := tracePath ∘ pathReverse ∘ X
  let h := fun m : ℕ => T/(m+1:ℕ)
  let E := fun m : ℕ => splitEdges (n:=n) (M:=M) ν g ε (h m) (m+1)
  let R := fun m : ℕ => reverseEdges (n:=n) (M:=M) (N:=m+1)
  let A := fun m : ℕ => readGrid m ∘ E m
  let B := fun m : ℕ => readGrid m ∘ R m ∘ E m
  let W := fun m : ℕ => fun z : PreparedSample n M => expWeight (-meshDefect ν g ε (h m) (m+1) z)
  have hmE (m : ℕ) : Measurable (E m) := measurable_pi_lambda _ fun i =>
    ((splitMesh_adapted ν g ε (h m) i).mono ((bathFiltration n M).le _) le_rfl).prodMk
    ((splitMesh_adapted ν g ε (h m) (i+1)).mono ((bathFiltration n M).le _) le_rfl)
  have hj : Continuous (momentumReverse (n:=n) (M:=M)) := continuous_fst.prodMk continuous_snd.neg
  have hmR (m : ℕ) : Measurable (R m) := measurable_pi_lambda _ fun i =>
    ((hj.comp continuous_snd).measurable.prodMk (hj.comp continuous_fst).measurable).comp (measurable_pi_apply i.rev)
  have hr (m : ℕ) : Measurable (readGrid (n:=n) (M:=M) m) := measurable_pi_lambda _ fun i =>
    measurable_fst.comp (measurable_pi_apply _)
  have hmF : Measurable F := trace_embedding.measurable.comp (equilibriumPath_measurable hν hg hε)
  have hmG : Measurable G := trace_embedding.measurable.comp (pathReverse_measurable.comp (equilibriumPath_measurable hν hg hε))
  have hw (m : ℕ) : Measurable (W m) := expWeight_continuous.measurable.comp
    ((meshDefect_adapted ν g ε (h m) (m+1)).mono ((bathFiltration n M).le _) le_rfl).neg
  have hw1 (z : PreparedSample n M) : Tendsto (fun m => W m z) atTop (𝓝 1) := by
    have hd := (splitMesh_defect_tendsto_zero hn hν hg hε z hT).comp (tendsto_add_atTop_nat 1)
    have he (N : ℕ) : ((T:ℝ)/N)/2 = (T:ℝ)/(2*N) := by ring
    have hd' : Tendsto (fun m => meshDefect ν g ε (h m) (m+1) z) atTop (𝓝 0) := by
      simpa only [h,meshDefect,Function.comp_apply,NNReal.coe_div,NNReal.coe_natCast,he] using hd
    simpa only [W,neg_zero,expWeight,Real.exp_zero,ENNReal.ofReal_one] using
      (expWeight_continuous.continuousAt.tendsto.comp hd'.neg)
  have hm (m) {q : (Fin (m+1) → Phase n M × Phase n M) → ℝ≥0∞} (hq : Measurable q) :
      (∫⁻ z, q (E m z) ∂P) = ∫⁻ z, W m z*q (R m (E m z)) ∂P := by
    have hh : 0<h m := div_pos hT (by positivity)
    have H := splitRecord_measure_reversal (M:=M) hn hν hg hε hh (m+1)
    change P.map (E m) = (P.withDensity (W m)).map (R m ∘ E m) at H
    rw [← lintegral_map hq (hmE m),H,lintegral_map hq ((hmR m).comp (hmE m)),
      lintegral_withDensity_eq_lintegral_mul _ (hw m) (g:=fun z => q ((R m ∘ E m) z)) (hq.comp ((hmR m).comp (hmE m)))]
    rfl
  change P.map F = P.map G
  apply ext_of_forall_lintegral_eq_of_IsFiniteMeasure
  intro f
  let q := fun y : ℕ → Phase n M => (f y : ℝ≥0∞)
  have hq : Continuous q := ENNReal.continuous_coe.comp f.continuous
  obtain ⟨c,hc⟩ := f.isBounded_range.bddAbove
  have hbd (y : ℕ → Phase n M) : q y ≤ c := ENNReal.coe_le_coe.mpr (hc (mem_range_self _))
  let a := fun m : ℕ => q ∘ A m
  let b := fun m : ℕ => q ∘ B m
  have ha (m : ℕ) : Measurable (a m) := hq.measurable.comp ((hr m).comp (hmE m))
  have hb (m : ℕ) : Measurable (b m) := hq.measurable.comp ((hr m).comp ((hmR m).comp (hmE m)))
  have h₁ (z) : Tendsto (fun m => a m z) atTop (𝓝 (q (F z))) :=
    hq.continuousAt.tendsto.comp (forward_trace_limit hν hg hε hn hT z)
  have h₂ (z) : Tendsto (fun m => b m z) atTop (𝓝 (q (G z))) :=
    hq.continuousAt.tendsto.comp (backward_trace_limit hν hg hε hn hT z)
  change (∫⁻ y, q y ∂P.map F) = ∫⁻ y, q y ∂P.map G
  rw [lintegral_map hq.measurable hmF,lintegral_map hq.measurable hmG]
  apply le_antisymm
  · apply weighted_test_le hb ha hw (fun m z => hbd _) h₂ h₁ hw1
    intro m
    have H := hm m (q:=q ∘ readGrid m ∘ R m) (hq.measurable.comp ((hr m).comp (hmR m)))
    have hRR (p : Fin (m+1) → Phase n M × Phase n M) : R m (R m p)=p := by
      funext i; simp [R,reverseEdges,reversePair,momentumReverse]
    simpa only [a,b,A,B,Function.comp_apply,hRR] using H
  · exact weighted_test_le ha hb hw (fun m z => hbd _) h₁ h₂ hw1
      (fun m => hm m (q:=q ∘ readGrid m) (hq.measurable.comp (hr m)))

/-- Full Borel path-law identity for the genuine continuous Gibbs-prepared
trajectory on every positive compact window. It includes all momenta and positions. -/
theorem equilibrium_path_reversal (hn : 0<n) {T : ℝ≥0} (hT : 0<T) :
    let P := preparedLaw n M ν g ε
    let X := equilibriumPath (n:=n) (M:=M) hν hg hε T
    P.map X = P.map (pathReverse ∘ X) := by
  have ht := (trace_embedding (n:=n) (M:=M)).measurable
  apply (trace_embedding (n:=n) (M:=M)).map_injective
  rw [Measure.map_map ht (equilibriumPath_measurable hν hg hε),Measure.map_map ht (pathReverse_measurable.comp (equilibriumPath_measurable hν hg hε))]
  exact trace_reversal hν hg hε hn hT

end
end SlabHeat3D
