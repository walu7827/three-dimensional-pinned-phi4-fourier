import SlabHeat3D.TwoSlotRecord
import SlabHeat3D.M6BridgeLaplace

/-! # M6: the positive-width bridge (paper eq. (bridge))

Paper `microscopic.tex`, §"Identification of the limit". With
`R_λ=(𝒦+λ)^{-1}=∫_0^∞e^{-λr}U_r dr` in transit units,

  `|G_n(λ/n)-g_n| ≤ C(√λ+δ_n/√λ)`.

Only the genuine semigroup pairing `⟨a,U_r f⟩ = transitPair ν g ε a f r` is
used, so `R_λ` enters through the resolvent pairing
`resolventPair ν g ε λ a f = ∫_0^∞e^{-λr}⟨a,U_r f⟩dr`, and the physical
admittance at width `λ` is `G_n(λ/n)=½-⟨B,R_λB⟩` (`widthAdmittance`).

* `resolvent_pair_dynkin`: `⟨a,R_λ𝒦p⟩=⟨a,p⟩-λ⟨a,R_λp⟩`, i.e.
  `R_λB-p=R_λ(z-λp)` after `B=z+𝒦p`. Only the integrated generator identity on
  the polynomial is used.
* `resolvent_pair_cauchy`: `|⟨a,R_λf⟩|≤‖f‖·(⟨Θa,R_λΘa⟩/λ)^{1/2}`. This is the
  paper's `‖XR_λf‖²≤λ⁻¹‖f‖²` step in the form actually needed: the left slot
  is moved to the right by path reversal, and
  `λ‖∫_0^∞e^{-λr}b(X_r)dr‖²=⟨b,R_λb⟩` by stationarity.
* `physical_width_bridge`: the bridge inequality for one trial, with the
  constant made explicit; `width_bridge_limit` along an Estimate 4.1 sequence.
-/

namespace SlabHeat3D
open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal Topology
noncomputable section
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ}
local notation "G" => gibbs n M ν g ε
local notation "P" => preparedLaw n M ν g ε

/-- `⟨a,R_λf⟩=∫_0^∞e^{-λr}⟨a,U_rf⟩dr` in transit units. -/
def resolventPair (ν g ε w : ℝ) (a f : Phase n M → ℝ) : ℝ :=
  ∫ r in Ioi (0:ℝ), Real.exp (-w*r)*transitPair ν g ε a f r

/-- The physical admittance at width `λ` in transit units,
`G_n(λ/n)=½-D⁻¹⟨σ,(λ/n-L)^{-1}σ⟩=½-⟨B,R_λB⟩`. -/
def widthAdmittance (n M : ℕ) [NeZero M] (ν g ε w : ℝ) : ℝ :=
  1/2-resolventPair (n:=n) (M:=M) ν g ε w transitSource transitSource

theorem m6_holder_abs {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f h : Ω → ℝ}
    (hf : MemLp f 2 μ) (hh : MemLp h 2 μ) :
    (∫ x,|f x*h x| ∂μ)≤Real.sqrt (∫ x,f x^2 ∂μ)*Real.sqrt (∫ x,h x^2 ∂μ) := by
  have k := integral_mul_norm_le_Lp_mul_Lq (μ:=μ) Real.HolderConjugate.two_two
    (f:=f) (g:=h) (by simpa using hf) (by simpa using hh)
  simpa only [Real.norm_eq_abs,abs_mul,Real.rpow_two,sq_abs,Real.sqrt_eq_rpow,one_div] using k

theorem m6_holder {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f h : Ω → ℝ}
    (hf : MemLp f 2 μ) (hh : MemLp h 2 μ) :
    |∫ x,f x*h x ∂μ|≤Real.sqrt (∫ x,f x^2 ∂μ)*Real.sqrt (∫ x,h x^2 ∂μ) :=
  (abs_integral_le_integral_abs).trans (m6_holder_abs hf hh)

theorem transit_pair_const_mul (a f : Phase n M → ℝ) (c r : ℝ) :
    transitPair ν g ε a (fun x => c*f x) r=c*transitPair ν g ε a f r := by
  unfold transitPair microPair; rw [← integral_const_mul]; congr 1; funext z; ring

theorem m6_weight_integrable {φ : ℝ → ℝ} (hc : Continuous φ) {C : ℝ} (hC : ∀ r, |φ r|≤C)
    {w : ℝ} (hw : 0<w) : IntegrableOn (fun r => Real.exp (-w*r)*φ r) (Ioi 0) := by
  refine Integrable.mono' ((m6_exp_integrableOn hw 0).const_mul C)
    ((by fun_prop : Continuous fun r => Real.exp (-w*r)*φ r).aestronglyMeasurable) ?_
  filter_upwards with r
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm C]
  exact mul_le_mul_of_nonneg_left (hC r) (Real.exp_pos _).le

variable (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
include hν hg hε

theorem m6_pair_bound (hn : 0<n) {a f : Phase n M → ℝ} (ha : HasTemperateGrowth a)
    (hf : HasTemperateGrowth f) (r : ℝ) :
    |transitPair ν g ε a f r|≤gibbsNorm ν g ε a*gibbsNorm ν g ε f :=
  transit_pair_bound hν hg hε hn ha.1.continuous.measurable (physical_trial_L2 hν hg hε ha)
    hf.1.continuous.measurable (physical_trial_L2 hν hg hε hf) r

theorem m6_resolvent_integrable (hn : 0<n) {a f : Phase n M → ℝ} (ha : HasTemperateGrowth a)
    (hf : HasTemperateGrowth f) {w : ℝ} (hw : 0<w) :
    IntegrableOn (fun r => Real.exp (-w*r)*transitPair ν g ε a f r) (Ioi 0) :=
  m6_weight_integrable (transit_pair_continuous hν hg hε hn ha hf) (m6_pair_bound hν hg hε hn ha hf) hw

theorem transit_pair_sub_right (hn : 0<n) {a f h : Phase n M → ℝ} (ha : HasTemperateGrowth a)
    (hf : HasTemperateGrowth f) (hh : HasTemperateGrowth h) (r : ℝ) :
    transitPair ν g ε a (fun x => f x-h x) r=transitPair ν g ε a f r-transitPair ν g ε a h r := by
  let X := fun z : PreparedSample n M => microPath ν g ε 0 z ((n:ℝ)*r)
  have hX : MeasurePreserving X P G := equilibrium_state_measurePreserving hν hg hε hn _
  have hF : MeasurePreserving (fun z : PreparedSample n M => z.1) P G := measurePreserving_fst
  have hA := (physical_trial_L2 hν hg hε ha).comp_measurePreserving hF
  have i1 := hA.integrable_mul ((physical_trial_L2 hν hg hε hf).comp_measurePreserving hX)
  have i2 := hA.integrable_mul ((physical_trial_L2 hν hg hε hh).comp_measurePreserving hX)
  change (∫ z,a z.1*(f (X z)-h (X z)) ∂P)=(∫ z,a z.1*f (X z) ∂P)-∫ z,a z.1*h (X z) ∂P
  have k := integral_sub i1 i2
  simp only [Pi.mul_apply, Function.comp_apply] at k
  rw [← k]; congr 1; funext z; ring

theorem resolvent_pair_sub_right (hn : 0<n) {a f h : Phase n M → ℝ} (ha : HasTemperateGrowth a)
    (hf : HasTemperateGrowth f) (hh : HasTemperateGrowth h) {w : ℝ} (hw : 0<w) :
    resolventPair ν g ε w a (fun x => f x-h x)=resolventPair ν g ε w a f-resolventPair ν g ε w a h := by
  unfold resolventPair
  rw [← integral_sub (m6_resolvent_integrable hν hg hε hn ha hf hw) (m6_resolvent_integrable hν hg hε hn ha hh hw)]
  congr 1; funext r; rw [transit_pair_sub_right hν hg hε hn ha hf hh]; ring

omit hν hg hε in
theorem resolvent_pair_const_mul (a f : Phase n M → ℝ) (c w : ℝ) :
    resolventPair ν g ε w a (fun x => c*f x)=c*resolventPair ν g ε w a f := by
  unfold resolventPair; simp only [transit_pair_const_mul]; rw [← integral_const_mul]
  congr 1; funext r; ring

/-- **`R_λ𝒦p=p-λR_λp` in pairing form.** With `𝒦=-nL`,
`⟨a,R_λ(nLp)⟩=λ⟨a,R_λp⟩-⟨a,p⟩`. Only the integrated generator identity on the
polynomial trial is used. -/
theorem resolvent_pair_dynkin (hn : 0<n) {a p : Phase n M → ℝ} (ha : HasTemperateGrowth a)
    (hp : HasTemperateGrowth p) {w : ℝ} (hw : 0<w) :
    resolventPair ν g ε w a (fun x => (n:ℝ)*generator ν g ε 0 p x)=
      w*resolventPair ν g ε w a p-∫ x,a x*p x ∂G := by
  have hL := physical_trial_generator_temperate ν g ε 0 hp
  let h := transitPair ν g ε a (generator ν g ε 0 p)
  have hc : Continuous h := transit_pair_continuous hν hg hε hn ha hL
  set C := gibbsNorm ν g ε a*gibbsNorm ν g ε (generator ν g ε 0 p)
  have hb : ∀ T, 0≤T → |h T|≤C*Real.exp (0*T) := by
    intro T _; simpa using m6_pair_bound hν hg hε hn ha hL T
  have lp := laplace_primitive hc le_rfl hw hb
  have dyn : ∀ T ∈ Ioi (0:ℝ), Real.exp (-w*T)*((n:ℝ)*∫ u in (0:ℝ)..T, h u)=
      Real.exp (-w*T)*transitPair ν g ε a p T-Real.exp (-w*T)*∫ x,a x*p x ∂G := by
    intro T hT
    rw [transit_pair_dynkin hν hg hε hn ha.1.continuous.measurable (physical_trial_L2 hν hg hε ha) hp
      (le_of_lt hT)]; ring
  have iH := m6_primitive_weight_integrable hc le_rfl hw hb
  calc resolventPair ν g ε w a (fun x => (n:ℝ)*generator ν g ε 0 p x)
      =(n:ℝ)*∫ r in Ioi (0:ℝ), Real.exp (-w*r)*h r := by
        rw [resolvent_pair_const_mul]; rfl
    _ =(n:ℝ)*(w*∫ T in Ioi (0:ℝ), Real.exp (-w*T)*∫ u in (0:ℝ)..T, h u) := by
        rw [lp]; field_simp
    _ = w*∫ T in Ioi (0:ℝ), Real.exp (-w*T)*((n:ℝ)*∫ u in (0:ℝ)..T, h u) := by
        rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
        congr 1; funext T; ring
    _ = w*∫ T in Ioi (0:ℝ), (Real.exp (-w*T)*transitPair ν g ε a p T-
          Real.exp (-w*T)*∫ x,a x*p x ∂G) := by
        rw [setIntegral_congr_fun measurableSet_Ioi dyn]
    _ = _ := by
        rw [integral_sub (m6_resolvent_integrable hν hg hε hn ha hp hw)
          ((m6_exp_integrableOn hw 0).mul_const _), integral_mul_const, m6_integral_exp_Ioi_zero hw]
        unfold resolventPair; field_simp

/-- Joint time–sample measurability of a continuous observable along the path. -/
theorem m6_path_measurable {b : Phase n M → ℝ} (hb : Continuous b) :
    Measurable (uncurry fun (r : ℝ) (z : PreparedSample n M) => b (microPath ν g ε 0 z ((n:ℝ)*r))) := by
  apply measurable_uncurry_of_continuous_of_measurable
  · intro z
    exact hb.comp ((preparedState_continuous hν hg hε 0 z).comp
      (continuous_real_toNNReal.comp (continuous_const.mul continuous_id)))
  · intro t
    exact hb.measurable.comp (((preparedState_progMeasurable hν hg hε 0).stronglyAdapted.adapted
      ((n:ℝ)*t).toNNReal).mono ((bathFiltration n M).le _) le_rfl)

/-- Stationary lag law: `E[b(X_{nr})b(X_{ns})]=⟨b,U_{|r-s|}b⟩`. -/
theorem m6_lag_pair (hn : 0<n) {b : Phase n M → ℝ} (hb : Measurable b) {r s : ℝ} (hr : 0≤r) (hs : 0 ≤ s) :
    (∫ z,b (microPath ν g ε 0 z ((n:ℝ)*r))*b (microPath ν g ε 0 z ((n:ℝ)*s)) ∂P)=
      transitPair ν g ε b b (|r-s|) := by
  have one {x y : ℝ} (hx : 0≤x) (hxy : x≤y) :
      (∫ z,b (microPath ν g ε 0 z ((n:ℝ)*x))*b (microPath ν g ε 0 z ((n:ℝ)*y)) ∂P)=
        transitPair ν g ε b b (y-x) := by
    have hn0 : (0:ℝ)≤n := Nat.cast_nonneg n
    have ha : 0≤(n:ℝ)*x := mul_nonneg hn0 hx
    have hd : 0≤(n:ℝ)*(y-x) := mul_nonneg hn0 (sub_nonneg.mpr hxy)
    have he := equilibrium_lag_pair (M:=M) hν hg hε hn ((n:ℝ)*x).toNNReal ((n:ℝ)*(y-x)).toNNReal
    let F := fun v : Phase n M × Phase n M => b v.1*b v.2
    have hF : Measurable F := (hb.comp measurable_fst).mul (hb.comp measurable_snd)
    have hh := (he.comp hF).integral_eq
    have hsum : ((n:ℝ)*x).toNNReal+((n:ℝ)*(y-x)).toNNReal=((n:ℝ)*y).toNNReal := by
      apply NNReal.eq
      simp only [NNReal.coe_add, Real.coe_toNNReal _ ha, Real.coe_toNNReal _ hd,
        Real.coe_toNNReal _ (mul_nonneg hn0 (hx.trans hxy))]
      ring
    rw [hsum] at hh
    simp only [F, Function.comp_apply, preparedState_zero hν hg hε] at hh
    simpa only [transitPair, microPair, microPath] using hh
  rcases le_total r s with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]; exact one hr h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    have := one hs h
    rw [← this]; congr 1; funext z; ring

set_option maxHeartbeats 1000000 in
/-- **Resolvent Cauchy–Schwarz.** `0≤⟨Θa,R_λΘa⟩` and
`|⟨a,R_λf⟩|≤‖f‖(⟨Θa,R_λΘa⟩/λ)^{1/2}`. -/
theorem resolvent_pair_cauchy (hn : 0<n) {a f : Phase n M → ℝ} (ha : HasTemperateGrowth a)
    (hf : HasTemperateGrowth f) {w : ℝ} (hw : 0<w) :
    0≤resolventPair ν g ε w (thetaReverse a) (thetaReverse a) ∧
      |resolventPair ν g ε w a f|≤
        gibbsNorm ν g ε f*Real.sqrt (resolventPair ν g ε w (thetaReverse a) (thetaReverse a)/w) := by
  letI : IsProbabilityMeasure P := prepared_probability hν hg hε
  let b := thetaReverse a
  let u := thetaReverse f
  have hbt : HasTemperateGrowth b := thetaReverse_temperate ha
  have hut : HasTemperateGrowth u := thetaReverse_temperate hf
  have hb2 : MemLp b 2 G := physical_trial_L2 hν hg hε hbt
  have hu2 : MemLp u 2 G := physical_trial_L2 hν hg hε hut
  have hJ : Measurable (momentumReverse (n:=n) (M:=M)) := momentum_reverse_temperate.1.continuous.measurable
  -- reversal: ⟨a,U_r f⟩=⟨Θf,U_rΘa⟩
  have rev : ∀ r, transitPair ν g ε a f r=transitPair ν g ε u b r := by
    intro r
    have := transit_pair_reverse hν hg hε hn (a:=b) (f:=f) (ha.1.continuous.measurable.comp hJ)
      hf.1.continuous.measurable r
    simpa only [b, thetaReverse_thetaReverse] using this
  let m := (volume : Measure ℝ).restrict (Ioi (0:ℝ))
  let B := fun (r : ℝ) (z : PreparedSample n M) => b (microPath ν g ε 0 z ((n:ℝ)*r))
  have hB : Measurable (uncurry B) := m6_path_measurable hν hg hε hbt.1.continuous
  have hF : MeasurePreserving (fun z : PreparedSample n M => z.1) P G := measurePreserving_fst
  have hBr (r : ℝ) : MemLp (B r) 2 P :=
    hb2.comp_measurePreserving (equilibrium_state_measurePreserving hν hg hε hn _)
  have hU : MemLp (fun z : PreparedSample n M => u z.1) 2 P := hu2.comp_measurePreserving hF
  have eU : (∫ z,(u z.1)^2 ∂P)=∫ x,f x^2 ∂G := by
    have k : (∫ z,(u z.1)^2 ∂P)=∫ x,u x^2 ∂G :=
      prepared_initial_law.integral_comp (f:=fun x => u x^2)
        ((hut.1.continuous.measurable.pow_const 2).aestronglyMeasurable)
    rw [k]
    have h := momentumReverse_gibbs (n:=n) (M:=M) ν g ε
    have k2 := integral_map (μ:=G) h.aemeasurable (f:=fun x => f x^2)
      (hf.1.continuous.measurable.pow_const 2).aestronglyMeasurable
    rw [h.map_eq] at k2
    simpa only [u,thetaReverse,Function.comp_apply] using k2.symm
  have eB (r : ℝ) : (∫ z,(B r z)^2 ∂P)=∫ x,b x^2 ∂G := by
    have hX := equilibrium_state_measurePreserving (n:=n) (M:=M) hν hg hε hn ((n:ℝ)*r).toNNReal
    exact (show HasLaw (preparedState ν g ε 0 ((n:ℝ)*r).toNNReal) G P from
      ⟨hX.measurable.aemeasurable,hX.map_eq⟩).integral_comp (f:=fun x => b x^2)
      ((hbt.1.continuous.measurable.pow_const 2).aestronglyMeasurable)
  set Nf := gibbsNorm ν g ε f
  set Nb := gibbsNorm ν g ε b
  have hNb : 0≤Nb := gibbsNorm_nonneg _
  have hNf : 0≤Nf := gibbsNorm_nonneg _
  have absUB (r : ℝ) : (∫ z,|u z.1*B r z| ∂P)≤Nf*Nb := by
    have k := m6_holder_abs hU (hBr r); rw [eU, eB] at k; exact k
  have absBB (r s : ℝ) : (∫ z,|B r z*B s z| ∂P)≤Nb*Nb := by
    have k := m6_holder_abs (hBr r) (hBr s); rw [eB, eB] at k; exact k
  have hexp : Measurable (fun r : ℝ => Real.exp (-w*r)) := by fun_prop
  have mexp : Integrable (fun r : ℝ => Real.exp (-w*r)) m := m6_exp_integrableOn hw 0
  -- first kernel: e^{-wr} u(X_0) b(X_{nr})
  let K1 := fun q : ℝ × PreparedSample n M => Real.exp (-w*q.1)*(u q.2.1*B q.1 q.2)
  have hK1 : Measurable K1 :=
    (hexp.comp measurable_fst).mul ((hut.1.continuous.measurable.comp (measurable_fst.comp measurable_snd)).mul hB)
  have hK1i : Integrable K1 (m.prod P) := by
    refine (integrable_prod_iff hK1.aestronglyMeasurable).mpr ⟨ae_of_all _ fun r => ?_, ?_⟩
    · refine ((hU.integrable_mul (hBr r)).const_mul (Real.exp (-w*r))).congr (ae_of_all _ fun z => ?_)
      simp only [K1, Pi.mul_apply]
    · refine Integrable.mono' (mexp.mul_const (Nf*Nb))
        hK1.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable (ae_of_all _ fun r => ?_)
      have e : (∫ z,‖K1 (r,z)‖ ∂P)=Real.exp (-w*r)*∫ z,|u z.1*B r z| ∂P := by
        rw [← integral_const_mul]; congr 1; funext z
        simp only [K1, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      rw [Real.norm_eq_abs, e, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => abs_nonneg _))]
      exact mul_le_mul_of_nonneg_left (absUB r) (Real.exp_pos _).le
  let Y := fun z : PreparedSample n M => ∫ r,Real.exp (-w*r)*B r z ∂m
  have h1 : resolventPair ν g ε w a f=∫ z,u z.1*Y z ∂P := by
    calc resolventPair ν g ε w a f=∫ r,∫ z,K1 (r,z) ∂P ∂m := by
          unfold resolventPair; congr 1; funext r
          rw [rev r]; simp only [K1, B, transitPair, microPair]; rw [integral_const_mul]
      _ = ∫ z,∫ r,K1 (r,z) ∂m ∂P := integral_integral_swap (f:=fun r z => K1 (r,z)) hK1i
      _ = _ := by
          congr 1; funext z; simp only [Y]; rw [← integral_const_mul]; congr 1; funext r
          simp only [K1]; ring
  -- second kernel: e^{-wr}b(X_{nr})·e^{-ws}b(X_{ns})
  let K2 := fun q : (ℝ × ℝ) × PreparedSample n M =>
    (Real.exp (-w*q.1.1)*B q.1.1 q.2)*(Real.exp (-w*q.1.2)*B q.1.2 q.2)
  have hB1 : Measurable (fun q : (ℝ × ℝ) × PreparedSample n M => B q.1.1 q.2) :=
    Measurable.comp (g:=uncurry B) (f:=fun q : (ℝ × ℝ) × PreparedSample n M => (q.1.1,q.2)) hB
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hB2 : Measurable (fun q : (ℝ × ℝ) × PreparedSample n M => B q.1.2 q.2) :=
    Measurable.comp (g:=uncurry B) (f:=fun q : (ℝ × ℝ) × PreparedSample n M => (q.1.2,q.2)) hB
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hK2 : Measurable K2 :=
    ((hexp.comp (measurable_fst.comp measurable_fst)).mul hB1).mul
      ((hexp.comp (measurable_snd.comp measurable_fst)).mul hB2)
  have mexp2 : Integrable (fun q : ℝ × ℝ => Real.exp (-w*q.1)*Real.exp (-w*q.2)) (m.prod m) :=
    mexp.mul_prod mexp
  have hK2i : Integrable K2 ((m.prod m).prod P) := by
    refine (integrable_prod_iff hK2.aestronglyMeasurable).mpr ⟨ae_of_all _ fun q => ?_, ?_⟩
    · refine (((hBr q.1).const_mul (Real.exp (-w*q.1))).integrable_mul
        ((hBr q.2).const_mul (Real.exp (-w*q.2)))).congr (ae_of_all _ fun z => ?_)
      simp only [K2, Pi.mul_apply]
    · refine Integrable.mono' (mexp2.mul_const (Nb*Nb))
        hK2.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable (ae_of_all _ fun q => ?_)
      have e : (∫ z,‖K2 (q,z)‖ ∂P)=(Real.exp (-w*q.1)*Real.exp (-w*q.2))*∫ z,|B q.1 z*B q.2 z| ∂P := by
        rw [← integral_const_mul]; congr 1; funext z
        simp only [K2, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]; ring
      have hp : 0≤Real.exp (-w*q.1)*Real.exp (-w*q.2) := by positivity
      rw [Real.norm_eq_abs, e, abs_of_nonneg (mul_nonneg hp (integral_nonneg fun _ => abs_nonneg _))]
      exact mul_le_mul_of_nonneg_left (absBB q.1 q.2) hp
  have sqY : ∀ z, Y z^2=∫ q,K2 (q,z) ∂(m.prod m) := by
    intro z
    rw [sq, ← integral_prod_mul (μ:=m) (ν:=m) (fun r => Real.exp (-w*r)*B r z)
      (fun r => Real.exp (-w*r)*B r z)]
  have iY2 : Integrable (fun z => Y z^2) P := by
    have := hK2i.integral_prod_right
    exact this.congr (ae_of_all _ fun z => (sqY z).symm)
  have hYm : AEStronglyMeasurable Y P := by
    have hK : Measurable (fun q : ℝ × PreparedSample n M => Real.exp (-w*q.1)*B q.1 q.2) :=
      (hexp.comp measurable_fst).mul hB
    exact hK.stronglyMeasurable.integral_prod_left.aestronglyMeasurable
  have hY2 : MemLp Y 2 P := (memLp_two_iff_integrable_sq hYm).mpr iY2
  -- the lag computation
  let c := transitPair ν g ε b b
  have hcc : Continuous c := transit_pair_continuous hν hg hε hn hbt hbt
  have hcb : ∀ u, |c u|≤Nb*Nb := m6_pair_bound hν hg hε hn hbt hbt
  let Fz := fun q : ℝ × ℝ => ∫ z,K2 (q,z) ∂P
  have hFz : Integrable Fz (m.prod m) := hK2i.integral_prod_left
  have EY2 : (∫ z,Y z^2 ∂P)=1/w*resolventPair ν g ε w b b := by
    calc (∫ z,Y z^2 ∂P)=∫ z,∫ q,K2 (q,z) ∂(m.prod m) ∂P := by
          congr 1; funext z; exact sqY z
      _ = ∫ q,Fz q ∂(m.prod m) := (integral_integral_swap (f:=fun q z => K2 (q,z)) hK2i).symm
      _ = ∫ r,∫ s,Fz (r,s) ∂m ∂m := integral_prod _ hFz
      _ = ∫ r in Ioi (0:ℝ),∫ s in Ioi (0:ℝ),Real.exp (-w*(r+s))*c |r-s| := by
          refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
          refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
          simp only [Fz, K2]
          have e : ∀ z, (Real.exp (-w*r)*B r z)*(Real.exp (-w*s)*B s z)=
              Real.exp (-w*(r+s))*(B r z*B s z) := by
            intro z; rw [show -w*(r+s)=-w*r+-w*s by ring, Real.exp_add]; ring
          simp only [e]
          rw [integral_const_mul]
          congr 1
          exact m6_lag_pair hν hg hε hn hbt.1.continuous.measurable (le_of_lt hr) (le_of_lt hs)
      _ = _ := laplace_lag_double hcc hcb hw
  have Y2nn : 0≤∫ z,Y z^2 ∂P := integral_nonneg fun _ => sq_nonneg _
  have rnn : 0≤resolventPair ν g ε w b b := by
    have : resolventPair ν g ε w b b=w*∫ z,Y z^2 ∂P := by rw [EY2]; field_simp
    rw [this]; exact mul_nonneg hw.le Y2nn
  refine ⟨rnn, ?_⟩
  rw [h1]
  have k := m6_holder hU hY2
  rw [eU, EY2] at k
  calc _ ≤ _ := k
    _ = _ := by congr 1; congr 1; ring

omit hν hg hε in
/-- The elementary bootstrap: `X≤E√X+c` forces `√X≤E+√c`. -/
theorem m6_bootstrap {X E c : ℝ} (hX : 0≤X) (hE : 0≤E) (hc : 0≤c) (h : X≤E*Real.sqrt X+c) :
    Real.sqrt X≤E+Real.sqrt c := by
  by_contra hlt; rw [not_le] at hlt
  have hs : Real.sqrt X^2=X := Real.sq_sqrt hX
  have ht : Real.sqrt c^2=c := Real.sq_sqrt hc
  have t0 : 0≤Real.sqrt c := Real.sqrt_nonneg _
  nlinarith [mul_pos (by linarith : 0<Real.sqrt X-E-Real.sqrt c) (by linarith : 0<Real.sqrt X),
    mul_nonneg t0 (by linarith : 0≤Real.sqrt X-Real.sqrt c)]

/-- `‖f-λh‖≤‖f‖+λ‖h‖` in `L²(μ)`. -/
theorem m6_norm_sub_le {f h : Phase n M → ℝ} (hf : HasTemperateGrowth f) (hh : HasTemperateGrowth h)
    {w : ℝ} (hw : 0≤w) :
    gibbsNorm ν g ε (fun x => f x-w*h x)≤gibbsNorm ν g ε f+w*gibbsNorm ν g ε h := by
  have f2 := physical_trial_L2 hν hg hε hf
  have h2 := physical_trial_L2 hν hg hε hh
  have i1 := f2.integrable_sq
  have i2 := h2.integrable_sq
  have i3 := f2.integrable_mul h2
  have j3 : Integrable (fun x => 2*w*(f x*h x)) G := i3.const_mul (2*w)
  have j2 : Integrable (fun x => w^2*h x^2) G := i2.const_mul _
  have e : (∫ x,(f x-w*h x)^2 ∂G)=(∫ x,f x^2 ∂G)-2*w*(∫ x,f x*h x ∂G)+w^2*∫ x,h x^2 ∂G := by
    calc (∫ x,(f x-w*h x)^2 ∂G)=∫ x,(f x^2-2*w*(f x*h x)+w^2*h x^2) ∂G := by
          congr 1; funext x; ring
      _ = _ := by
          have k1 := integral_add (i1.sub j3) j2
          have k2 := integral_sub i1 j3
          simp only [Pi.sub_apply] at k1
          rw [k1, k2, integral_const_mul, integral_const_mul]
  have hc := m6_holder f2 h2
  have hA : 0≤∫ x,f x^2 ∂G := integral_nonneg fun _ => sq_nonneg _
  have hB : 0≤∫ x,h x^2 ∂G := integral_nonneg fun _ => sq_nonneg _
  unfold gibbsNorm; rw [e]
  have sA := Real.sq_sqrt hA
  have sB := Real.sq_sqrt hB
  have nA := Real.sqrt_nonneg (∫ x,f x^2 ∂G)
  have nB := Real.sqrt_nonneg (∫ x,h x^2 ∂G)
  have hsum : 0≤Real.sqrt (∫ x,f x^2 ∂G)+w*Real.sqrt (∫ x,h x^2 ∂G) := by positivity
  rw [← Real.sqrt_sq hsum]
  apply Real.sqrt_le_sqrt
  have hC : -(∫ x,f x*h x ∂G)≤Real.sqrt (∫ x,f x^2 ∂G)*Real.sqrt (∫ x,h x^2 ∂G) :=
    (neg_le_abs _).trans hc
  nlinarith [mul_le_mul_of_nonneg_left hC (by linarith : (0:ℝ)≤2*w)]

/-- **Paper (bridge).** For one smooth temperate trial `p` with residual
`z=B-𝒦p` and intercept `g=½-⟨B,p⟩`, at every width `λ>0`,
`|G_n(λ/n)-g|≤E²+E|⟨B,p⟩|^{1/2}` with `E=(‖z‖+λ‖p‖)/√λ`. With `‖p‖≤C` and
`‖z‖≤Cδ_n` this is the paper's `C(√λ+δ_n/√λ)`. -/
theorem physical_width_bridge (hn : 0<n) {p : Phase n M → ℝ} (hp : HasTemperateGrowth p)
    {w : ℝ} (hw : 0<w) :
    let E := (gibbsNorm ν g ε (transitTrialResidual ν g ε p)+w*gibbsNorm ν g ε p)/Real.sqrt w
    |widthAdmittance n M ν g ε w-trialIntercept ν g ε p|≤
      E^2+E*Real.sqrt |∫ x,transitSource x*p x ∂G| := by
  intro E
  have hB : HasTemperateGrowth (transitSource (n:=n) (M:=M)) := transit_source_temperate
  set z := transitTrialResidual ν g ε p
  have hz : HasTemperateGrowth z := transit_trial_residual_temperate ν g ε hp
  have hL := physical_trial_generator_temperate ν g ε 0 hp
  have hnL : HasTemperateGrowth (fun x => (n:ℝ)*generator ν g ε 0 p x) :=
    (HasTemperateGrowth.const _).mul hL
  have hwp : HasTemperateGrowth (fun x => w*p x) := (HasTemperateGrowth.const _).mul hp
  let f := fun x => z x-w*p x
  have hf : HasTemperateGrowth f := hz.sub hwp
  have eB : (transitSource (n:=n) (M:=M))=fun x => z x-(n:ℝ)*generator ν g ε 0 p x := by
    funext x; simp only [z, transitTrialResidual]; ring
  set X := resolventPair ν g ε w (transitSource (n:=n) (M:=M)) transitSource
  set c := ∫ x,(transitSource (n:=n) (M:=M)) x*p x ∂G
  have key : X=resolventPair ν g ε w transitSource f+c := by
    have h1 : X=resolventPair ν g ε w transitSource (fun x => z x-(n:ℝ)*generator ν g ε 0 p x) :=
      congrArg (resolventPair ν g ε w transitSource) eB
    rw [h1, resolvent_pair_sub_right hν hg hε hn hB hz hnL hw, resolvent_pair_dynkin hν hg hε hn hB hp hw]
    have h2 : resolventPair ν g ε w transitSource f=
        resolventPair ν g ε w transitSource z-w*resolventPair ν g ε w transitSource p := by
      rw [resolvent_pair_sub_right hν hg hε hn hB hz hwp hw, resolvent_pair_const_mul]
    rw [h2]; ring
  have hdiff : widthAdmittance n M ν g ε w-trialIntercept ν g ε p=-resolventPair ν g ε w transitSource f := by
    unfold widthAdmittance trialIntercept
    change (1/2-X)-(1/2-c)=_
    rw [key]; ring
  obtain ⟨hX0, hcs⟩ := resolvent_pair_cauchy hν hg hε hn hB hf hw
  rw [thetaReverse_transitSource] at hX0 hcs
  have hsw : 0<Real.sqrt w := Real.sqrt_pos.mpr hw
  have hNf := m6_norm_sub_le hν hg hε hz hp hw.le
  have hE0 : 0≤E := by
    have := gibbsNorm_nonneg (n:=n) (M:=M) (ν:=ν) (g:=g) (ε:=ε) z
    have := gibbsNorm_nonneg (n:=n) (M:=M) (ν:=ν) (g:=g) (ε:=ε) p
    positivity
  have hρ : |resolventPair ν g ε w transitSource f|≤E*Real.sqrt X := by
    refine hcs.trans ?_
    rw [Real.sqrt_div hX0]
    have hsX := Real.sqrt_nonneg X
    calc gibbsNorm ν g ε f*(Real.sqrt X/Real.sqrt w)
        ≤(gibbsNorm ν g ε z+w*gibbsNorm ν g ε p)*(Real.sqrt X/Real.sqrt w) :=
          mul_le_mul_of_nonneg_right hNf (by positivity)
      _ = E*Real.sqrt X := by simp only [E]; ring
  have hboot : Real.sqrt X≤E+Real.sqrt |c| := by
    refine m6_bootstrap hX0 hE0 (abs_nonneg c) ?_
    linarith [key, le_abs_self c, (abs_le.mp hρ).2]
  rw [hdiff, abs_neg]
  calc _ ≤ E*Real.sqrt X := hρ
    _ ≤ E*(E+Real.sqrt |c|) := mul_le_mul_of_nonneg_left hboot hE0
    _ = _ := by ring

omit hε in
/-- **(bridge) along an Estimate 4.1 sequence.** If the widths `λ_k→λ>0` and the
trials `p_k` satisfy Estimate 4.1 (`‖p_k‖≤C`, `‖z_k‖≤Cδ_{n_k}`, `g_k→𝒢`), then
`limsup_k|G_{n_k}(λ_k/n_k)-g_k|≤C²λ+C√λ·|½-𝒢|^{1/2}`, the paper's
`C_ℓ√λ` with an explicit constant. -/
theorem width_bridge_limit {N Ms : ℕ → ℕ} [∀ k, NeZero (Ms k)] {eps : ℕ → ℝ}
    (hN : Tendsto N atTop atTop) (heps : ∀ᶠ k in atTop, 0≤eps k) {b C 𝒢 : ℝ} (hb : 0<b)
    (A : PoissonApproximation ν g N Ms eps b C 𝒢) {w : ℕ → ℝ} {w0 : ℝ} (hw0 : 0<w0)
    (hw : Tendsto w atTop (𝓝 w0)) :
    ∀ η>0, ∀ᶠ k in atTop,
      |widthAdmittance (N k) (Ms k) ν g (eps k) (w k)-trialIntercept ν g (eps k) (A.trial k)|≤
        (C*Real.sqrt w0)^2+C*Real.sqrt w0*Real.sqrt |1/2-𝒢|+η := by
  intro η hη
  let δ := fun k => cutError b (N k)
  have δ0 : Tendsto δ atTop (𝓝 0) := by
    have wδ : Tendsto (fun k => Real.exp (Real.log (N k)^(1/22:ℝ))*δ k^2) atTop (𝓝 0) :=
      (cut_window_vanishes hb (by norm_num) (by norm_num)).comp hN
    have sq : Tendsto (fun k => δ k^2) atTop (𝓝 0) := by
      refine squeeze_zero (fun k => sq_nonneg _) (fun k => ?_) wδ
      have hw1 : 1≤Real.exp (Real.log (N k)^(1/22:ℝ)) :=
        Real.one_le_exp (Real.rpow_nonneg (Real.log_natCast_nonneg _) _)
      nlinarith only [hw1,sq_nonneg (δ k)]
    have h := sq.sqrt
    simp only [Real.sqrt_zero] at h
    exact h.congr fun k => Real.sqrt_sq (cutError_nonneg b _)
  let Eb := fun k => (C*δ k+w k*C)/Real.sqrt (w k)
  have hsw0 : 0<Real.sqrt w0 := Real.sqrt_pos.mpr hw0
  have hEb : Tendsto Eb atTop (𝓝 (C*Real.sqrt w0)) := by
    have h := ((δ0.const_mul C).add (hw.mul_const C)).div (hw.sqrt) hsw0.ne'
    have e : (C*0+w0*C)/Real.sqrt w0=C*Real.sqrt w0 := by
      rw [mul_zero, zero_add, div_eq_iff hsw0.ne']
      nth_rewrite 1 [← Real.sq_sqrt hw0.le]; ring
    rw [e] at h; exact h
  let cc := fun k => |1/2-trialIntercept ν g (eps k) (A.trial k)|
  have hcc : Tendsto cc atTop (𝓝 |1/2-𝒢|) := (tendsto_const_nhds.sub A.intercept).abs
  have hF : Tendsto (fun k => Eb k^2+Eb k*Real.sqrt (cc k)) atTop
      (𝓝 ((C*Real.sqrt w0)^2+C*Real.sqrt w0*Real.sqrt |1/2-𝒢|)) :=
    (hEb.pow 2).add (hEb.mul hcc.sqrt)
  have ev := hF.eventually (gt_mem_nhds (lt_add_of_pos_right _ hη))
  have hwpos := hw.eventually (lt_mem_nhds hw0)
  filter_upwards [ev, hwpos, heps, hN.eventually_ge_atTop 1, A.norm_trial, A.norm_residual] with
    k hk hwk hek hNk hnt hnr
  have hn : 0<N k := hNk
  have br := physical_width_bridge hν hg hek hn (A.temperate k) hwk
  simp only at br
  set Ek := (gibbsNorm ν g (eps k) (transitTrialResidual ν g (eps k) (A.trial k))+
    w k*gibbsNorm ν g (eps k) (A.trial k))/Real.sqrt (w k)
  have hswk : 0<Real.sqrt (w k) := Real.sqrt_pos.mpr hwk
  have nz := gibbsNorm_nonneg (ν:=ν) (g:=g) (ε:=eps k) (transitTrialResidual ν g (eps k) (A.trial k))
  have np := gibbsNorm_nonneg (ν:=ν) (g:=g) (ε:=eps k) (A.trial k)
  have hE0 : 0≤Ek := by positivity
  have hEk : Ek≤Eb k := by
    simp only [Ek, Eb]
    apply div_le_div_of_nonneg_right _ hswk.le
    have : w k*gibbsNorm ν g (eps k) (A.trial k)≤w k*C := mul_le_mul_of_nonneg_left hnt hwk.le
    have h2 : gibbsNorm ν g (eps k) (transitTrialResidual ν g (eps k) (A.trial k))≤C*δ k := hnr
    linarith
  have hc : |∫ x,transitSource x*A.trial k x ∂gibbs (N k) (Ms k) ν g (eps k)|=cc k := by
    simp only [cc, trialIntercept]; congr 1; ring
  rw [hc] at br
  have hsc := Real.sqrt_nonneg (cc k)
  calc _ ≤ Ek^2+Ek*Real.sqrt (cc k) := br
    _ ≤ Eb k^2+Eb k*Real.sqrt (cc k) := by
        have := pow_le_pow_left₀ hE0 hEk 2
        nlinarith [mul_le_mul_of_nonneg_right hEk hsc]
    _ ≤ _ := hk.le

end
end SlabHeat3D
