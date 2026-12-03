import SlabHeat3D.PathReversal
import SlabHeat3D.EquilibriumHeat

/-! Fixed-window physical heat fluctuations, source orthogonality, and conditioning on the endpoint. -/
namespace SlabHeat3D
open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory
noncomputable section
variable {n M : ℕ} [NeZero M]
private abbrev I := Set.Icc (0:ℝ) 1
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
include hν hg hε

private def replay (T : ℝ≥0) (p : C(I,Phase n M)) (s : ℝ) : Phase n M :=
  p (Set.projIcc 0 1 zero_le_one (s/(T:ℝ)))

omit [NeZero M] hν hg hε in
private theorem replay_cont (T : ℝ≥0) :
    Continuous (fun b : C(I,Phase n M) × ℝ => replay T b.1 b.2) :=
  continuous_eval.comp (continuous_fst.prodMk ((continuous_projIcc (h:=(zero_le_one : (0:ℝ) ≤ 1))).comp (continuous_snd.div_const (T:ℝ))))

omit hν hg hε in
private theorem replay_observables (T : ℝ≥0) :
    Measurable (fun p : C(I,Phase n M) => recordQ ν g ε T (replay T p)) ∧
    Measurable (fun p : C(I,Phase n M) => recordS T (replay T p)) := by
  have hX := replay_cont (n:=n) (M:=M) T
  have he (s : ℝ) : Continuous (fun p : C(I,Phase n M) => replay T p s) := hX.comp (continuous_id.prodMk continuous_const)
  have hport (i : BathPort M) : Continuous (portP (n:=n) i) := (continuous_apply _).comp continuous_snd
  have hint (v : Phase n M → ℝ) (hv : Continuous v) :
      Measurable (fun p : C(I,Phase n M) => ∫ t in (0:ℝ)..(T:ℝ), v (replay T p t)) := by
    simp_rw [intervalIntegral.integral_of_le T.coe_nonneg]
    exact (hv.comp hX).stronglyMeasurable.integral_prod_right'.measurable
  have hface (i : BathPort M) : Measurable (fun p : C(I,Phase n M) => faceRecordHeat ν g ε T (replay T p) i) :=
    ((((hport i).comp (he T)).measurable.pow_const 2).sub (((hport i).comp (he 0)).measurable.pow_const 2)).div_const 2
    |>.add (hint _ ((hport i).mul (portGrad_continuous ν g ε i)))
  constructor
  · exact ((Finset.measurable_sum _ fun a _ => hface (false,a)).sub
      (Finset.measurable_sum _ fun a _ => hface (true,a))).div_const 2
  · apply hint (fun x : Phase n M => sigma x.2)
    unfold sigma; fun_prop

omit hν hg hε in
private theorem observable_congr (T : ℝ≥0) {X Y : ℝ → Phase n M} (h : EqOn X Y (Icc 0 (T:ℝ))) :
    recordQ ν g ε T X = recordQ ν g ε T Y ∧ recordS T X = recordS T Y := by
  have hh : EqOn X Y (uIcc 0 (T:ℝ)) := by rwa [uIcc_of_le T.coe_nonneg]
  have he (i : BathPort M) : faceRecordHeat ν g ε T X i = faceRecordHeat ν g ε T Y i := by
    unfold faceRecordHeat
    rw [h ⟨T.coe_nonneg,le_rfl⟩,h ⟨le_rfl,T.coe_nonneg⟩]
    congr 1
    exact intervalIntegral.integral_congr fun u hu => by rw [hh hu]
  exact ⟨congrArg signedFaceSum (funext he),intervalIntegral.integral_congr fun u hu => by rw [hh hu]⟩

private theorem replay_original {T : ℝ≥0} (hT : 0<T) (z : PreparedSample n M) :
    EqOn (replay T (equilibriumPath hν hg hε T z)) (microPath ν g ε 0 z) (Icc 0 (T:ℝ)) := by
  intro t ht
  have hpos : 0<(T:ℝ) := hT
  have ht' : t/(T:ℝ)∈Icc (0:ℝ) 1 := ⟨div_nonneg ht.1 hpos.le,(div_le_one hpos).mpr ht.2⟩
  simp only [replay,Set.projIcc_of_mem _ ht',equilibriumPath,ContinuousMap.coe_mk]
  congr 1; field_simp

omit [NeZero M] hν hg hε in
private theorem replay_reverse {T : ℝ≥0} (hT : 0<T) (p : C(I,Phase n M)) :
    EqOn (replay T (pathReverse p)) (reversedRecord T (replay T p)) (Icc 0 (T:ℝ)) := by
  intro t ht
  have hpos : 0<(T:ℝ) := hT
  have ht' : t/(T:ℝ)∈Icc (0:ℝ) 1 := ⟨div_nonneg ht.1 hpos.le,(div_le_one hpos).mpr ht.2⟩
  have hs : ((T:ℝ)-t)/(T:ℝ)∈Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr ht.2) hpos.le,(div_le_one hpos).mpr (sub_le_self _ ht.1)⟩
  have hh : unitInterval.symm (⟨t/(T:ℝ),ht'⟩ : I) = ⟨((T:ℝ)-t)/(T:ℝ),hs⟩ := by
    apply Subtype.ext; change 1-t/(T:ℝ)=((T:ℝ)-t)/(T:ℝ); field_simp
  simp only [replay,pathReverse,reversedRecord,ContinuousMap.coe_mk,Set.projIcc_of_mem _ ht',
    Set.projIcc_of_mem _ hs,hh,momentumReverse]

/-- The two signed heat combinations have the same distribution on the
original trajectory: Q+S transforms into S-Q under physical path reversal. -/
theorem equilibrium_heat_reflection (hn : 0<n) {T : ℝ≥0} (hT : 0<T) :
    let Q := fun z : PreparedSample n M => recordQ ν g ε T (microPath ν g ε 0 z)
    let S := fun z : PreparedSample n M => recordS T (microPath ν g ε 0 z)
    IdentDistrib (Q+S) (S-Q) (preparedLaw n M ν g ε) (preparedLaw n M ν g ε) := by
  let P := preparedLaw n M ν g ε
  let X := equilibriumPath (n:=n) (M:=M) hν hg hε T
  let Q := fun z : PreparedSample n M => recordQ ν g ε T (microPath ν g ε 0 z)
  let S := fun z : PreparedSample n M => recordS T (microPath ν g ε 0 z)
  let F := fun p : C(I,Phase n M) => recordQ ν g ε T (replay T p) + recordS T (replay T p)
  have hX : IdentDistrib X (pathReverse ∘ X) P P :=
    ⟨(equilibriumPath_measurable hν hg hε).aemeasurable,(pathReverse_measurable.comp (equilibriumPath_measurable hν hg hε)).aemeasurable,
      equilibrium_path_reversal hν hg hε hn hT⟩
  have hm := replay_observables (n:=n) (M:=M) (ν:=ν) (g:=g) (ε:=ε) T
  have H := hX.comp (u:=F) (hm.1.add hm.2)
  have h0 (z : PreparedSample n M) := observable_congr (ν:=ν) (g:=g) (ε:=ε) T (replay_original hν hg hε hT z)
  have hr (z : PreparedSample n M) := observable_congr (ν:=ν) (g:=g) (ε:=ε) T (replay_reverse hT (X z))
  have h₁ : F ∘ X = Q + S := by
    funext z; exact congrArg₂ (·+·) (h0 z).1 (h0 z).2
  have h₂ : F ∘ pathReverse ∘ X = S - Q := by
    funext z; change recordQ ν g ε T (replay T (pathReverse (X z))) + recordS T (replay T (pathReverse (X z))) = _
    rw [(hr z).1,(hr z).2,recordQ_reversed,recordS_reversed]
    change -recordQ ν g ε T (replay T (X z)) + recordS T (replay T (X z)) = S z-Q z
    rw [(h0 z).1,(h0 z).2]; change -Q z+S z=S z-Q z; ring
  rwa [h₁,h₂] at H

/-- The physical signed heat and integrated source are separately in L²,
their product is integrable with expectation zero, and their second
moments sum to the full port variance. -/
theorem equilibrium_heat_fluctuation (hn : 0<n) {T : ℝ≥0} (hT : 0<T) :
    let P := preparedLaw n M ν g ε
    let Q := fun z : PreparedSample n M => recordQ ν g ε T (microPath ν g ε 0 z)
    let S := fun z : PreparedSample n M => recordS T (microPath ν g ε 0 z)
    MemLp Q 2 P ∧ MemLp S 2 P ∧ Integrable (Q*S) P ∧ (∫ z, Q z * S z ∂P) = 0 ∧
      (∫ z, (Q z)^2 ∂P) + (∫ z, (S z)^2 ∂P) = (T:ℝ)*area M := by
  let P := preparedLaw n M ν g ε
  let Q := fun z : PreparedSample n M => recordQ ν g ε T (microPath ν g ε 0 z)
  let S := fun z : PreparedSample n M => recordS T (microPath ν g ε 0 z)
  obtain ⟨Y,_,he,_⟩ := equilibrium_heat_L2_limit (M:=M) hν hg hε hn T
  have hp : MemLp (Q+S) 2 P := (Lp.memLp Y).ae_eq he
  have law : IdentDistrib (Q+S) (S-Q) P P := equilibrium_heat_reflection hν hg hε hn hT
  have hm := law.memLp_iff.mp hp
  have hQ : MemLp Q 2 P := by
    apply ((hp.sub hm).const_smul (1/2:ℝ)).ae_eq
    filter_upwards with z; simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.add_apply]; ring
  have hS : MemLp S 2 P := by
    apply ((hp.add hm).const_smul (1/2:ℝ)).ae_eq
    filter_upwards with z; simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.add_apply]; ring
  have hI : Integrable (Q*S) P := hQ.integrable_mul hS
  have hsame := (law.comp (u:=fun r : ℝ => r^2) (measurable_id.pow_const 2)).integral_eq
  have eqp (z) : (Q z+S z)^2 = ((Q z)^2+(S z)^2)+2*(Q z*S z) := by ring
  have eqm (z) : (S z-Q z)^2 = ((Q z)^2+(S z)^2)-2*(Q z*S z) := by ring
  have hIs : Integrable (fun z => (Q z)^2+(S z)^2) P := hQ.integrable_sq.add hS.integrable_sq
  have hIp : Integrable (fun z => 2*(Q z*S z)) P := hI.const_mul 2
  change (∫ z, (Q z+S z)^2 ∂P) = ∫ z, (S z-Q z)^2 ∂P at hsame
  simp_rw [eqp,eqm] at hsame
  rw [integral_add hIs hIp,integral_sub hIs hIp,integral_const_mul] at hsame
  have hz : (∫ z, Q z*S z ∂P) = 0 := by linarith
  refine ⟨hQ,hS,hI,hz,?_⟩
  have Hv := equilibrium_physical_heat_isometry (M:=M) hν hg hε hn T
  change (∫ z, (Q z+S z)^2 ∂P) = _ at Hv
  simp_rw [eqp] at Hv
  rwa [integral_add hIs hIp,integral_const_mul,hz,mul_zero,add_zero,integral_add hQ.integrable_sq hS.integrable_sq] at Hv

/-- The equilibrium statistic F_T(Q)=V_T of the paper, including its
actual area normalization. The response derivative is a separate statement. -/
theorem equilibrium_V_bounds (hn : 0<n) {T : ℝ≥0} (hT : 0<T) :
    let P := preparedLaw n M ν g ε
    let Q := fun z : PreparedSample n M => recordQ ν g ε T (microPath ν g ε 0 z)
    let S := fun z : PreparedSample n M => recordS T (microPath ν g ε 0 z)
    let V := (∫ z, (Q z)^2 ∂P)/(2*area M*(T:ℝ))
    V = 1/2 - (∫ z, (S z)^2 ∂P)/(2*area M*(T:ℝ)) ∧ V ∈ Icc (0:ℝ) (1/2) := by
  let P := preparedLaw n M ν g ε
  let Q := fun z : PreparedSample n M => recordQ ν g ε T (microPath ν g ε 0 z)
  let S := fun z : PreparedSample n M => recordS T (microPath ν g ε 0 z)
  have HH := (equilibrium_heat_fluctuation (M:=M) hν hg hε hn hT).2.2.2.2
  let a := ∫ z, (Q z)^2 ∂P
  let b := ∫ z, (S z)^2 ∂P
  change a+b = (T:ℝ)*area M at HH
  have ha : 0≤a := integral_nonneg fun _ => sq_nonneg _
  have hb : 0≤b := integral_nonneg fun _ => sq_nonneg _
  have hM : 0<area M := by unfold area; have := NeZero.pos M; positivity
  have ht : 0<(T:ℝ) := hT
  have hd : 0<2*area M*(T:ℝ) := by positivity
  change a/(2*area M*(T:ℝ)) = 1/2-b/(2*area M*(T:ℝ)) ∧ _
  have he : a/(2*area M*(T:ℝ)) = 1/2-b/(2*area M*(T:ℝ)) := by field_simp; linarith
  exact ⟨he,div_nonneg ha hd.le,he.trans_le (sub_le_self _ (div_nonneg hb hd.le))⟩

/-- Information carried by the terminal position and momentum of the original slab. -/
abbrev equilibriumEndpointSigma (n M : ℕ) [NeZero M] (ν g ε : ℝ) (T : ℝ≥0) : MeasurableSpace (PreparedSample n M) :=
  MeasurableSpace.comap (preparedState ν g ε 0 T) inferInstance

/-- Square of the actual conditional L² norm, with the sigma-algebra
generated by the terminal microscopic state. -/
theorem equilibrium_endpoint_source_bound (hn : 0<n) {T : ℝ≥0} (hT : 0<T) :
    let P := preparedLaw n M ν g ε
    let S := fun z : PreparedSample n M => recordS T (microPath ν g ε 0 z)
    (∫ z, (P[S | equilibriumEndpointSigma n M ν g ε T] z)^2 ∂P) ≤ (T:ℝ)*area M := by
  let P := preparedLaw n M ν g ε
  let S := fun z : PreparedSample n M => recordS T (microPath ν g ε 0 z)
  let Q := fun z : PreparedSample n M => recordQ ν g ε T (microPath ν g ε 0 z)
  letI : IsProbabilityMeasure P := prepared_probability hν hg hε
  have hm : equilibriumEndpointSigma n M ν g ε T ≤ (inferInstance : MeasurableSpace (PreparedSample n M)) := (((preparedState_progMeasurable hν hg hε 0).stronglyAdapted.adapted T).mono
    ((bathFiltration n M).le T) le_rfl).comap_le
  obtain ⟨_,hS,_,_,hsum⟩ := equilibrium_heat_fluctuation (M:=M) hν hg hε hn hT
  change MemLp S 2 P at hS
  let L := hS.toLp S
  let C : Lp ℝ 2 P := condExpL2 ℝ ℝ hm L
  have hC : ⇑C =ᵐ[P] P[S | equilibriumEndpointSigma n M ν g ε T] := hS.condExpL2_ae_eq_condExp (𝕜:=ℝ) hm
  have hs : ⇑L =ᵐ[P] S := hS.coeFn_toLp
  have hnorm (Y : Lp ℝ 2 P) : ‖Y‖^2 = ∫ z, (Y z)^2 ∂P := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    simp_rw [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
  have hc : ‖C‖ ≤ ‖L‖ := norm_condExpL2_coe_le hm L
  calc
    (∫ z, (P[S | equilibriumEndpointSigma n M ν g ε T] z)^2 ∂P) = ‖C‖^2 := (integral_congr_ae (hC.pow_const 2)).symm.trans (hnorm C).symm
    _ ≤ ‖L‖^2 := pow_le_pow_left₀ (norm_nonneg _) hc 2
    _ = ∫ z, (S z)^2 ∂P := (hnorm L).trans (integral_congr_ae (hs.pow_const 2))
    _ ≤ _ := by
      change (∫ z, (Q z)^2 ∂P)+(∫ z, (S z)^2 ∂P)=(T:ℝ)*area M at hsum
      linarith [show 0 ≤ ∫ z, (Q z)^2 ∂P from integral_nonneg fun _ => sq_nonneg _]

private theorem endpoint_reverse_pair (hn : 0<n) {T : ℝ≥0} (hT : 0<T) (s : ℝ≥0) (hs : s≤T) :
    let X := preparedState (n:=n) (M:=M) ν g ε 0
    let P := preparedLaw n M ν g ε
    IdentDistrib (fun z => (X s z,X T z)) (fun z => (momentumReverse (X (T-s) z),momentumReverse (X 0 z))) P P := by
  let P := preparedLaw n M ν g ε
  let X := equilibriumPath (n:=n) (M:=M) hν hg hε T
  let v := fun p : C(I,Phase n M) => (replay T p s,replay T p T)
  have hx : IdentDistrib X (pathReverse ∘ X) P P :=
    ⟨(equilibriumPath_measurable hν hg hε).aemeasurable,(pathReverse_measurable.comp (equilibriumPath_measurable hν hg hε)).aemeasurable,
      equilibrium_path_reversal hν hg hε hn hT⟩
  have hme (u : ℝ) : Measurable (fun p : C(I,Phase n M) => replay T p u) :=
    ((replay_cont T).comp (continuous_id.prodMk continuous_const)).measurable
  have H := hx.comp (u:=v) ((hme s).prodMk (hme T))
  have h₁ (z) := replay_original hν hg hε hT (n:=n) (M:=M) z
  have h₂ (z) := replay_reverse hT (X z)
  have ha : v ∘ X = fun z => (preparedState ν g ε 0 s z,preparedState ν g ε 0 T z) := by
    funext z; dsimp only [v,Function.comp_apply]
    rw [h₁ z ⟨s.coe_nonneg,hs⟩,h₁ z ⟨T.coe_nonneg,le_rfl⟩]; simp [microPath]
  have hb : v ∘ pathReverse ∘ X = fun z => (momentumReverse (preparedState ν g ε 0 (T-s) z),
      momentumReverse (preparedState ν g ε 0 0 z)) := by
    funext z; dsimp only [v,Function.comp_apply]
    rw [h₂ z ⟨s.coe_nonneg,hs⟩,h₂ z ⟨T.coe_nonneg,le_rfl⟩]
    change (momentumReverse (replay T (X z) ((T:ℝ)-s)), momentumReverse (replay T (X z) ((T:ℝ)-T))) = _
    rw [sub_self,h₁ z ⟨sub_nonneg.mpr (show (s:ℝ)≤T from hs),sub_le_self _ s.coe_nonneg⟩,
      h₁ z ⟨le_rfl,T.coe_nonneg⟩,← NNReal.coe_sub hs]
    simp [microPath]
  rwa [ha,hb] at H

/-- The actual equilibrium two-time distribution depends only on the lag.
Composing two path reversals proves this without assuming a Markov semigroup. -/
theorem equilibrium_lag_pair (hn : 0<n) (s u : ℝ≥0) :
    let X := preparedState (n:=n) (M:=M) ν g ε 0
    let P := preparedLaw n M ν g ε
    IdentDistrib (fun z => (X s z,X (s+u) z)) (fun z => (X 0 z,X u z)) P P := by
  rcases eq_or_lt_of_le (zero_le u) with hu|hu
  · subst u; simp only [add_zero]
    have a := preparedState_equilibrium_law (M:=M) hn hν hg hε s
    have b := preparedState_initial_law (n:=n) (M:=M) hν hg hε 0
    have H : IdentDistrib (preparedState ν g ε 0 s) (preparedState ν g ε 0 0)
        (preparedLaw n M ν g ε) (preparedLaw n M ν g ε) := ⟨a.aemeasurable,b.aemeasurable,a.map_eq.trans b.map_eq.symm⟩
    exact H.comp (measurable_id.prodMk measurable_id)
  · have ha := endpoint_reverse_pair (M:=M) hν hg hε hn (T:=s+u) (by positivity) s le_self_add
    have hb := endpoint_reverse_pair (M:=M) hν hg hε hn hu 0 (zero_le _)
    dsimp only at ha hb ⊢
    simp only [add_tsub_cancel_left] at ha
    simp only [tsub_zero] at hb
    exact ha.trans hb.symm


end
end SlabHeat3D
