import SlabHeat3D.OscillatorySource
namespace SlabHeat3D
open Finset MeasureTheory Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Topology NNReal ComplexConjugate
variable {n M k : ℕ} [NeZero M]
local notation "Ph" => Phase n M
local notation "V" => slabVolume n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
local notation "γ" => gibbs n M ν g ε
local notation "TG" => Function.HasTemperateGrowth

local notation "Θ" => momentumReverse (n:=n) (M:=M)
local notation "P" => truePair (n:=n) (M:=M) ν g ε
local notation "L" => equilibriumAction ν g ε
variable (hn : 0<n) {T : ℝ} (ξ : ℝ)

include hν hg he hn

/-- Interchange the physical time integral in S_eta and the reversed
Gibbs bracket. The fixed-board envelope is used only for Fubini. -/
theorem source_read_time (ht : 0≤T) {f : Ph → ℂ} (hf : MemLp f 2 γ) :
    sourceRead ν g ε T ξ f=(∫ t in (0:ℝ)..T,portPhase ξ t*P f t)/(V:ℂ) := by
  letI := gibbs_probability (n:=n) (M:=M) hν hg he
  let m := (volume : Measure ℝ).restrict (Ioc 0 T)
  let R := trueSource (n:=n) (M:=M) ν g ε
  obtain ⟨b,hb,h⟩ := transition_source_envelope (M:=M) hν hg he hn ⟨T,ht⟩
  have a := hf.comp_measurePreserving (momentumReverse_gibbs ν g ε)
  let u := fun t x => (R t x:ℂ)*portPhase ξ t*f (Θ x)
  have i : Integrable (Function.uncurry u) (m.prod γ) := by
    have r := Complex.continuous_ofReal.measurable.comp
      (transition_source_measurable (n:=n) (M:=M) hν hg he)
    have w : Measurable (fun p : ℝ × Ph => portPhase ξ p.1) :=
      (phase_cont ξ).measurable.comp measurable_fst
    have j := a.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd (μ:=m))
    refine ((integrable_const (μ:=m) (1:ℝ)).mul_prod (hb.integrable_mul a.norm)).mono'
      ((r.mul w).aestronglyMeasurable.mul j) ?_
    have q : ∀ᵐ t ∂m,t ∈ Ioc 0 T := ae_restrict_mem measurableSet_Ioc
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae q] with p hp
    change ‖(R p.1 p.2:ℂ)*portPhase ξ p.1*f (Θ p.2)‖≤1*(b p.2*‖f (Θ p.2)‖)
    rw [norm_mul,norm_mul,Complex.norm_real,port_phase_unit,mul_one,one_mul]
    exact mul_le_mul_of_nonneg_right (h _ (Ioc_subset_Icc_self hp) _) (norm_nonneg _)
  rw [sourceRead,intervalIntegral.integral_of_le ht]
  congr 1
  simp only [oscillatorySource,←integral_mul_const,truePair,←integral_const_mul]
  refine (integral_integral_swap (f:=u) i).symm.trans ?_
  apply integral_congr_ae; filter_upwards with t
  apply integral_congr_ae; filter_upwards with x
  unfold u R
  ring

theorem true_pair_deriv {f : Ph → ℂ} (hf : TG f) {t : ℝ} (ht : 0<t) :
    HasDerivAt (P f) (P (L f) t) t := by
  have a := temperate_complex_mem hν hg he hf
  have b := temperate_complex_mem hν hg he (action_growth hf ν g ε)
  have p : OnGenerator ν g ε (a.toLp f) (b.toLp (L f)) := by
    refine ⟨Complex.re ∘ f,Complex.im ∘ f,Complex.reCLM.hasTemperateGrowth.comp hf,
      Complex.imCLM.hasTemperateGrowth.comp hf,?_,b.coeFn_toLp⟩
    exact a.coeFn_toLp.trans (ae_of_all _ fun x => (Complex.re_add_im _).symm)
  have eq {y : Ph → ℂ} (m : MemLp y 2 γ) (s : ℝ) :
      sourceFunctional hν hg he hn s (m.toLp y)=P y s := by
    rw [functional_pair]
    apply integral_congr_ae
    filter_upwards [(momentumReverse_gibbs ν g ε).quasiMeasurePreserving.ae_eq m.coeFn_toLp]
      with x hx
    exact congrArg (fun z : ℂ => (trueSource ν g ε s x:ℂ)*z) hx
  have d := generator_pair_derivative hν hg he hn p ht
  simp_rw [eq a,eq b] at d
  exact d

/-- Detailed balance and integration of the phase. Both boundary
values are kept here, including the phase at T. -/
theorem source_read_parts (ht : 0≤T) {f : Ph → ℂ} (hf : TG f) :
    sourceRead ν g ε T ξ (L f)+((ξ:ℂ)*Complex.I)*sourceRead ν g ε T ξ f=
      (portPhase ξ T*P f T-P f 0)/(V:ℂ) := by
  have a := temperate_complex_mem hν hg he hf
  have b := temperate_complex_mem hν hg he (action_growth hf ν g ε)
  have c := (reversed_trace hν hg he hn a 0).1
  have d := (reversed_trace hν hg he hn b 0).1
  let s := (ξ:ℂ)*Complex.I
  have u : Continuous (fun t => portPhase ξ t*P f t) := (phase_cont ξ).mul c
  have v : Continuous (fun t => portPhase ξ t*P (L f) t) := (phase_cont ξ).mul d
  have w : Continuous (fun t => s*(portPhase ξ t*P f t)) := continuous_const.mul u
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht u.continuousOn
    (f':=fun t => portPhase ξ t*P (L f) t+s*(portPhase ξ t*P f t))
    (fun t h => ((port_phase_deriv ξ t).mul
      (true_pair_deriv hν hg he hn hf h.1)).congr_deriv (by dsimp [s]; ring))
    ((v.intervalIntegrable ..).add (w.intervalIntegrable ..))
  rw [intervalIntegral.integral_add (v.intervalIntegrable ..) (w.intervalIntegrable ..),
    intervalIntegral.integral_const_mul,show portPhase ξ 0=1 by simp [portPhase],one_mul] at e
  rw [source_read_time hν hg he hn ξ ht b,source_read_time hν hg he hn ξ ht a,
    ←mul_div_assoc,←add_div,e]

end
end SlabHeat3D
