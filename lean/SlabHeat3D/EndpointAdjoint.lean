import SlabHeat3D.SourceCorrelation
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.FactorsThrough

/-! The integrated adjoint source represented on the interacting Gibbs phase space. -/
namespace SlabHeat3D
open MeasureTheory ProbabilityTheory Filter Set Function
open scoped ENNReal NNReal BigOperators Topology
noncomputable section
variable {n M : ℕ} [NeZero M]
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
local notation "P" => preparedLaw n M ν g ε
local notation "Gibbs" => gibbs n M ν g ε
include hν hg hε
local notation "terminalInfo" => equilibriumEndpointSigma n M ν g ε

/-- Test the integrated source at the actual terminal state. The Gibbs pairing
is with the transition expectation driven by the original baths. -/
theorem equilibrium_terminal_pairing (hn : 0<n) (T : ℝ≥0) (f : Phase n M → ℝ)
    (hf : Measurable f) (h2 : MemLp f 2 Gibbs) :
    (∫ z, recordS T (microPath ν g ε 0 z) * f (preparedState ν g ε 0 T z) ∂P) =
      ∫ u in (0:ℝ)..T, ∫ x, sigma x.2 * equilibriumTransition ν g ε u f x ∂Gibbs := by
  letI : IsProbabilityMeasure P := prepared_probability hν hg hε
  let B := f ∘ preparedState ν g ε 0 T
  let A := equilibriumSourceAt (n:=n) (M:=M) ν g ε
  let R := fun u => ∫ x, sigma x.2 * equilibriumTransition ν g ε u f x ∂Gibbs
  have hmB : Measurable B := hf.comp (equilibrium_state_measurePreserving hν hg hε hn T).measurable
  have hb : MemLp B 2 P := h2.comp_measurePreserving (equilibrium_state_measurePreserving hν hg hε hn T)
  have hA := equilibriumSourceAt_measurable (n:=n) (M:=M) hν hg hε
  let K := fun s z => A s z * B z
  have hk : Measurable (uncurry K) := hA.mul (hmB.comp measurable_snd)
  let L := (volume : Measure ℝ).restrict (Ioc 0 (T:ℝ))
  letI : IsFiniteMeasure L := Real.isFiniteMeasure_restrict_Ioc _ _
  have hi : Integrable (uncurry K) (L.prod P) := by
    refine (integrable_prod_iff hk.aestronglyMeasurable).mpr ⟨ae_of_all _ (fun s => (equilibrium_source_memLp hν hg hε hn s).integrable_mul hb),?_⟩
    let C := ((∫ x : Phase n M, (sigma x.2)^2 ∂Gibbs) + ∫ z, (B z)^2 ∂P)/2
    apply Integrable.mono' (integrable_const C) hk.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    filter_upwards with s
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have ha := equilibrium_source_memLp (M:=M) hν hg hε hn s
    have H := integral_mono (ha.integrable_mul hb).norm ((ha.integrable_sq.add hb.integrable_sq).div_const 2)
      (fun z => show ‖A s z*B z‖ ≤ (A s z^2+B z^2)/2 by
        rw [Real.norm_eq_abs,abs_mul]; nlinarith [sq_nonneg (|A s z|-|B z|),sq_abs (A s z),sq_abs (B z)])
    simpa only [K,A,C,Pi.mul_apply,Pi.add_apply,integral_div,integral_add ha.integrable_sq hb.integrable_sq,equilibrium_source_power hν hg hε hn] using H
  have lag (s : ℝ) (hs : s ∈ Ioc 0 (T:ℝ)) : (∫ z, K s z ∂P) = R ((T:ℝ)-s) := by
    have H := equilibrium_lag_pair (M:=M) hν hg hε hn s.toNNReal ((T:ℝ)-s).toNNReal
    let test := fun v : Phase n M × Phase n M => sigma v.1.2 * f v.2
    have hm : Measurable test := (sigma_phase_continuous.measurable.comp measurable_fst).mul (hf.comp measurable_snd)
    have HH := (H.comp hm).integral_eq
    have ht : s.toNNReal + ((T:ℝ)-s).toNNReal = T := by
      apply NNReal.eq; simp [Real.toNNReal_of_nonneg hs.1.le,Real.toNNReal_of_nonneg (sub_nonneg.mpr hs.2)]
    change (∫ z, A s z * f (preparedState ν g ε 0 (s.toNNReal+((T:ℝ)-s).toNNReal) z) ∂P) = _ at HH
    rw [ht] at HH
    exact HH.trans (by simpa only [equilibriumSourceAt,microPath,Real.toNNReal_zero] using equilibrium_source_transition_pairing hν hg hε hn ((T:ℝ)-s) f h2)
  have aem : ∀ᵐ s ∂L, s ∈ Ioc 0 (T:ℝ) := ae_restrict_mem measurableSet_Ioc
  calc
    _ = ∫ z, ∫ s, K s z ∂L ∂P := by
      apply integral_congr_ae; filter_upwards with z
      simp only [recordS,intervalIntegral.integral_of_le T.coe_nonneg,K,L,integral_mul_const]; rfl
    _ = ∫ s, ∫ z, K s z ∂P ∂L := (integral_integral_swap (f:=K) hi).symm
    _ = ∫ s in (0:ℝ)..T, R ((T:ℝ)-s) := by
      rw [intervalIntegral.integral_of_le T.coe_nonneg]; exact integral_congr_ae (aem.mono lag)
    _ = _ := by simpa only [sub_self,sub_zero] using intervalIntegral.integral_comp_sub_left R (T:ℝ) (a:=0) (b:=T)

/-- Gibbs-space representation of the integrated adjoint source. Its pairing
with every measurable Gibbs L² test is the time integral of the actual transition
pairings. The representative evaluated at the endpoint is the conditional source. -/
theorem equilibrium_integrated_adjoint_source (hn : 0<n) {T : ℝ≥0} (hT : 0<T) :
    let X := preparedState (n:=n) (M:=M) ν g ε 0 T
    let S := fun z : PreparedSample n M => recordS T (microPath ν g ε 0 z)
    let m := equilibriumEndpointSigma n M ν g ε T
    ∃ H : Phase n M → ℝ, Measurable H ∧ MemLp H 2 Gibbs ∧ P[S | m] = H ∘ X ∧
      (∫ x, (H x)^2 ∂Gibbs) ≤ (T:ℝ)*area M ∧
      ∀ f : Phase n M → ℝ, Measurable f → MemLp f 2 Gibbs →
        (∫ x, H x * f x ∂Gibbs) = ∫ u in (0:ℝ)..T, ∫ x, sigma x.2 * equilibriumTransition ν g ε u f x ∂Gibbs := by
  let X := preparedState (n:=n) (M:=M) ν g ε 0 T
  let S := fun z : PreparedSample n M => recordS T (microPath ν g ε 0 z)
  letI : IsProbabilityMeasure P := prepared_probability hν hg hε
  have hx := equilibrium_state_measurePreserving (M:=M) hν hg hε hn T
  have law := preparedState_equilibrium_law (M:=M) hn hν hg hε T
  have hm : (terminalInfo T) ≤ (inferInstance : MeasurableSpace (PreparedSample n M)) := hx.measurable.comap_le
  have hS : MemLp S 2 P := (equilibrium_heat_fluctuation (M:=M) hν hg hε hn hT).2.1
  have C : StronglyMeasurable[terminalInfo T] (P[S | terminalInfo T]) := stronglyMeasurable_condExp
  obtain ⟨H,hH,e⟩ := C.exists_eq_measurable_comp (f:=X)
  have hH2 : MemLp H 2 Gibbs := by
    rw [← hx.map_eq,memLp_map_measure_iff hH.aestronglyMeasurable hx.aemeasurable]
    change MemLp (H ∘ X) 2 P
    rw [←e]; exact hS.condExp
  refine ⟨H,hH.measurable,hH2,e,?_,?_⟩
  · have b := equilibrium_endpoint_source_bound (M:=M) hν hg hε hn hT
    change (∫ z, ((P[S | terminalInfo T]) z)^2 ∂P) ≤ _ at b
    rw [e] at b
    exact (law.integral_comp (hH.pow 2).aestronglyMeasurable).symm.trans_le b
  · intro f hf hf2
    let B := f ∘ X
    have hb : MemLp B 2 P := hf2.comp_measurePreserving hx
    have mb : StronglyMeasurable[terminalInfo T] B := (hf.comp (Measurable.of_comap_le (le_rfl : (terminalInfo T) ≤ (terminalInfo T)))).stronglyMeasurable
    have he := condExp_mul_of_stronglyMeasurable_right mb (hS.integrable_mul hb) (hS.integrable (by norm_num))
    calc
      (∫ x, H x*f x ∂Gibbs) = ∫ z, H (X z)*B z ∂P := (law.integral_comp (hH.measurable.mul hf).aestronglyMeasurable).symm
      _ = ∫ z, ((P[S | terminalInfo T])*B) z ∂P := by rw [e]; rfl
      _ = ∫ z, (S*B) z ∂P := (integral_congr_ae he.symm).trans (integral_condExp hm)
      _ = _ := equilibrium_terminal_pairing hν hg hε hn T f hf hf2

/-- The weak integral of the adjoint source exists uniquely in the Gibbs Hilbert
space and has norm at most the paper's square root of time times area. -/
theorem equilibrium_adjoint_norm (hn : 0<n) {T : ℝ≥0} (hT : 0<T) :
    ∃! H : Lp ℝ 2 Gibbs, ‖H‖ ≤ Real.sqrt ((T:ℝ)*area M) ∧
      ∀ f : Lp ℝ 2 Gibbs, inner ℝ H f =
        ∫ u in (0:ℝ)..T, ∫ x, sigma x.2 * equilibriumTransition ν g ε u f x ∂Gibbs := by
  obtain ⟨h,_,hh,_,hb,hpair⟩ := equilibrium_integrated_adjoint_source (M:=M) hν hg hε hn hT
  let H := hh.toLp h
  have hH : ⇑H =ᵐ[Gibbs] h := hh.coeFn_toLp
  have hp (f : Lp ℝ 2 Gibbs) : inner ℝ H f =
      ∫ u in (0:ℝ)..T, ∫ x, sigma x.2 * equilibriumTransition ν g ε u f x ∂Gibbs := by
    rw [← hpair f (Lp.stronglyMeasurable f).measurable (Lp.memLp f),L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hH] with x hx
    change f x * H x = h x * f x
    rw [hx,mul_comm]
  refine ⟨H,⟨Real.le_sqrt_of_sq_le ?_,hp⟩,?_⟩
  · rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    calc
      _ = ∫ x, (h x)^2 ∂Gibbs := by
        apply integral_congr_ae; filter_upwards [hH] with x hx
        change H x * H x = (h x)^2
        rw [hx,sq]
      _ ≤ _ := hb
  · intro Y hY
    exact ext_inner_right ℝ (fun f => (hY.2 f).trans (hp f).symm)

end
end SlabHeat3D
