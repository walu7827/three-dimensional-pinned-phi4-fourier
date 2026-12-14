import SlabHeat3D.TrialPlaneWindow
import SlabHeat3D.PolynomialAdjoint

/-! # M2: paper §4.2, from the approximate Poisson solution to the response

This file formalizes (twoslot), (record) and (budget) of the three-dimensional
paper, in the order of its proof, on the original finite slab.

* `𝒦=-nL` acts only on the smooth temperate trial `p`, through the actual
  generator `generator ν g ε 0`. The residual is `z = B-𝒦p`, which is
  `transitTrialResidual ν g ε p = B+nLp`.
* `⟨a,U_r f⟩` with `U_r=e^{-r𝒦}=P_{nr}` is `transitPair ν g ε a f r`, the
  genuine equilibrium two-time pairing `E[a(X_0) f(X_{nr})]`.
* `Θf(q,p)=f(q,-p)` is `thetaReverse f`.

The paper uses `𝒦^*=Θ𝒦Θ` only through two pairings: the endpoint reversal of
the genuine stationary trajectory (`physical_micro_pair_reversal`) and the
integrated generator identity on the polynomial (`physical_micro_pair_dynkin`).
No identity for the full domain of `𝒦` or for its inverse is used.
-/

namespace SlabHeat3D
open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal Topology
noncomputable section
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ}
local notation "G" => gibbs n M ν g ε
local notation "P" => preparedLaw n M ν g ε

/-- `⟨a,U_r f⟩` in transit units, `U_r=P_{nr}`. -/
def transitPair (ν g ε : ℝ) (a f : Phase n M → ℝ) (r : ℝ) : ℝ :=
  microPair ν g ε a f ((n:ℝ)*r)

/-- Momentum reversal `Θf(q,p)=f(q,-p)`. -/
def thetaReverse (f : Phase n M → ℝ) : Phase n M → ℝ := f ∘ momentumReverse

/-- The norm of `L²(μ)` for the interacting Gibbs measure. -/
def gibbsNorm (ν g ε : ℝ) (f : Phase n M → ℝ) : ℝ :=
  Real.sqrt (∫ x,f x^2 ∂gibbs n M ν g ε)

theorem gibbsNorm_nonneg (f : Phase n M → ℝ) : 0≤gibbsNorm ν g ε f := Real.sqrt_nonneg _

omit [NeZero M] in
theorem thetaReverse_thetaReverse (f : Phase n M → ℝ) : thetaReverse (thetaReverse f)=f := by
  funext x; simp [thetaReverse,momentumReverse]

theorem thetaReverse_temperate {f : Phase n M → ℝ} (hf : HasTemperateGrowth f) :
    HasTemperateGrowth (thetaReverse f) :=
  hf.comp (momentum_reverse_temperate (n:=n) (M:=M))

/-- `ΘB=B`: the face source is even in the momenta. -/
theorem thetaReverse_transitSource : thetaReverse (transitSource (n:=n) (M:=M))=transitSource := by
  funext x; simp [thetaReverse,momentumReverse,transitSource,sigma]

private theorem holder_two {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f h : Ω → ℝ}
    (hf : MemLp f 2 μ) (hh : MemLp h 2 μ) :
    |∫ x,f x*h x ∂μ|≤Real.sqrt (∫ x,f x^2 ∂μ)*Real.sqrt (∫ x,h x^2 ∂μ) := by
  apply (norm_integral_le_integral_norm (μ:=μ) (fun x => f x*h x)).trans
  have k := integral_mul_norm_le_Lp_mul_Lq (μ:=μ) Real.HolderConjugate.two_two
    (f:=f) (g:=h) (by simpa using hf) (by simpa using hh)
  simpa only [Real.norm_eq_abs,abs_mul,Real.rpow_two,sq_abs,Real.sqrt_eq_rpow,one_div] using k

theorem gibbsNorm_thetaReverse {f : Phase n M → ℝ} (hf : Measurable f) :
    gibbsNorm ν g ε (thetaReverse f)=gibbsNorm ν g ε f := by
  have h := momentumReverse_gibbs (n:=n) (M:=M) ν g ε
  unfold gibbsNorm; congr 1
  have k := integral_map (μ:=G) h.aemeasurable (f:=fun x => f x^2) (hf.pow_const 2).aestronglyMeasurable
  rw [h.map_eq] at k
  simpa only [thetaReverse,Function.comp_apply] using k.symm

variable (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
include hν hg hε

omit hν hg hε in
theorem transit_pair_nonpos {a f : Phase n M → ℝ} {r : ℝ} (hr : r≤0) :
    transitPair ν g ε a f r=transitPair ν g ε a f 0 := by
  have h : ((n:ℝ)*r).toNNReal=((n:ℝ)*0).toNNReal := by
    rw [mul_zero,Real.toNNReal_zero]
    exact Real.toNNReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hr)
  simp only [transitPair,microPair,microPath,h]

theorem transit_pair_zero {a f : Phase n M → ℝ} (ha : Measurable a) (hf : Measurable f) :
    transitPair ν g ε a f 0=∫ x,a x*f x ∂G := by
  unfold transitPair; rw [mul_zero]; exact physical_micro_pair_zero hν hg hε ha hf

theorem transit_pair_continuous (hn : 0<n) {a f : Phase n M → ℝ}
    (ha : HasTemperateGrowth a) (hf : HasTemperateGrowth f) : Continuous (transitPair ν g ε a f) :=
  (physical_micro_pair_continuous hν hg hε hn (physical_trial_L2 hν hg hε ha) hf.1.continuous
    (physical_trial_L2 hν hg hε hf)).comp (continuous_const.mul continuous_id)

/-- `|⟨a,U_r f⟩|≤‖a‖‖f‖`: the genuine semigroup is an `L²(μ)` contraction. -/
theorem transit_pair_bound (hn : 0<n) {a f : Phase n M → ℝ} (ha : Measurable a) (ha2 : MemLp a 2 G)
    (hf : Measurable f) (hf2 : MemLp f 2 G) (r : ℝ) :
    |transitPair ν g ε a f r|≤gibbsNorm ν g ε a*gibbsNorm ν g ε f := by
  letI := prepared_probability (n:=n) (M:=M) hν hg hε
  let X := fun z : PreparedSample n M => microPath ν g ε 0 z ((n:ℝ)*r)
  have hX : MeasurePreserving X P G := equilibrium_state_measurePreserving hν hg hε hn _
  have hF : MeasurePreserving (fun z : PreparedSample n M => z.1) P G := measurePreserving_fst
  have hA : MemLp (fun z : PreparedSample n M => a z.1) 2 P := ha2.comp_measurePreserving hF
  have hY : MemLp (fun z => f (X z)) 2 P := hf2.comp_measurePreserving hX
  have e1 : (∫ z,(a z.1)^2 ∂P)=∫ x,a x^2 ∂G :=
    (show HasLaw (fun z : PreparedSample n M => z.1) G P from ⟨hF.measurable.aemeasurable,hF.map_eq⟩).integral_comp
      ((ha.pow_const 2).aestronglyMeasurable)
  have e2 : (∫ z,(f (X z))^2 ∂P)=∫ x,f x^2 ∂G :=
    (show HasLaw X G P from ⟨hX.measurable.aemeasurable,hX.map_eq⟩).integral_comp
      ((hf.pow_const 2).aestronglyMeasurable)
  have h := holder_two hA hY
  rw [e1,e2] at h
  exact h

/-- Pairing form of `𝒦^*=Θ𝒦Θ` at the semigroup level:
`⟨Θa,U_r f⟩=⟨Θf,U_r a⟩`, from reversal of the genuine stationary path. -/
theorem transit_pair_reverse (hn : 0<n) {a f : Phase n M → ℝ} (ha : Measurable a) (hf : Measurable f)
    (r : ℝ) : transitPair ν g ε (thetaReverse a) f r=transitPair ν g ε (thetaReverse f) a r := by
  have hJ : Measurable (momentumReverse (n:=n) (M:=M)) := momentum_reverse_temperate.1.continuous.measurable
  have key : ∀ t : ℝ, 0≤t → microPair ν g ε (thetaReverse a) f t=microPair ν g ε (thetaReverse f) a t := by
    intro t ht
    rw [physical_micro_pair_reversal hν hg hε hn (a:=thetaReverse a) (ha.comp hJ) hf ht]
    change microPair ν g ε (thetaReverse f) (thetaReverse (thetaReverse a)) t=_
    rw [thetaReverse_thetaReverse]
  rcases le_or_gt 0 r with hr|hr
  · exact key _ (mul_nonneg (Nat.cast_nonneg n) hr)
  · rw [transit_pair_nonpos hr.le,transit_pair_nonpos hr.le]
    unfold transitPair; rw [mul_zero]; exact key 0 le_rfl

/-- `⟨Θa,f⟩=⟨Θf,a⟩` in `L²(μ)`. -/
theorem gibbs_pair_reverse (hn : 0<n) {a f : Phase n M → ℝ} (ha : Measurable a) (hf : Measurable f) :
    (∫ x,thetaReverse a x*f x ∂G)=∫ x,thetaReverse f x*a x ∂G := by
  have hJ : Measurable (momentumReverse (n:=n) (M:=M)) := momentum_reverse_temperate.1.continuous.measurable
  rw [←transit_pair_zero hν hg hε (show Measurable (thetaReverse a) from ha.comp hJ) hf,
    ←transit_pair_zero hν hg hε (show Measurable (thetaReverse f) from hf.comp hJ) ha]
  exact transit_pair_reverse hν hg hε hn ha hf 0

/-- Integrated generator identity on the trial, in transit units:
`n∫_0^r⟨a,U_u L p⟩du=⟨a,U_r p⟩-⟨a,p⟩`, i.e. `∫_0^r U_u𝒦p du=(I-U_r)p`. -/
theorem transit_pair_dynkin (hn : 0<n) {a p : Phase n M → ℝ} (ha : Measurable a) (ha2 : MemLp a 2 G)
    (hp : HasTemperateGrowth p) {r : ℝ} (hr : 0≤r) :
    (n:ℝ)*(∫ u in (0:ℝ)..r,transitPair ν g ε a (generator ν g ε 0 p) u)=
      transitPair ν g ε a p r-∫ x,a x*p x ∂G := by
  have h := physical_micro_pair_dynkin hν hg hε hn ha ha2 hp (mul_nonneg (Nat.cast_nonneg n) hr)
  unfold transitPair; rw [h]
  simpa only [smul_eq_mul,mul_zero] using intervalIntegral.smul_integral_comp_mul_left
    (a:=0) (b:=r) (microPair ν g ε a (generator ν g ε 0 p)) (n:ℝ)

/-- `B=Θ𝒦p+Θz` in the left slot: `⟨B,U_r f⟩=⟨Θz,U_r f⟩-n⟨ΘLp,U_r f⟩`. -/
theorem transit_pair_source_split (hn : 0<n) {p f : Phase n M → ℝ} (hp : HasTemperateGrowth p)
    (hf : HasTemperateGrowth f) (r : ℝ) :
    transitPair ν g ε transitSource f r=
      transitPair ν g ε (thetaReverse (transitTrialResidual ν g ε p)) f r-
        (n:ℝ)*transitPair ν g ε (thetaReverse (generator ν g ε 0 p)) f r := by
  let z := transitTrialResidual ν g ε p
  let L := generator ν g ε 0 p
  have hpt (x : Phase n M) : transitSource x=thetaReverse z x-(n:ℝ)*thetaReverse L x := by
    have e := congrFun (thetaReverse_transitSource (n:=n) (M:=M)) x
    rw [←e]; simp only [thetaReverse,Function.comp_apply,z,L,transitTrialResidual]; ring
  let X := fun w : PreparedSample n M => microPath ν g ε 0 w ((n:ℝ)*r)
  have hX : MeasurePreserving X P G := equilibrium_state_measurePreserving hν hg hε hn _
  have hF : MeasurePreserving (fun w : PreparedSample n M => w.1) P G := measurePreserving_fst
  have hz2 : MemLp (thetaReverse z) 2 G :=
    physical_trial_L2 hν hg hε (thetaReverse_temperate (transit_trial_residual_temperate ν g ε hp))
  have hL2 : MemLp (thetaReverse L) 2 G :=
    physical_trial_L2 hν hg hε (thetaReverse_temperate (physical_trial_generator_temperate ν g ε 0 hp))
  have hY : MemLp (fun w => f (X w)) 2 P := (physical_trial_L2 hν hg hε hf).comp_measurePreserving hX
  have i1 := (hz2.comp_measurePreserving hF).integrable_mul hY
  have i2 := ((hL2.comp_measurePreserving hF).integrable_mul hY).const_mul (n:ℝ)
  have e : (fun w : PreparedSample n M => transitSource w.1*f (X w))=
      fun w => thetaReverse z w.1*f (X w)-(n:ℝ)*(thetaReverse L w.1*f (X w)) := by
    funext w; rw [hpt]; ring
  change (∫ w,transitSource w.1*f (X w) ∂P)=
    (∫ w,thetaReverse z w.1*f (X w) ∂P)-(n:ℝ)*∫ w,thetaReverse L w.1*f (X w) ∂P
  rw [e,integral_sub (f:=fun w => thetaReverse z w.1*f (X w))
    (g:=fun w => (n:ℝ)*(thetaReverse L w.1*f (X w))) i1 i2,integral_const_mul]

/-- **Paper (twoslot).** The exact signed identity, obtained by using
`B=𝒦^*Θp+Θz` in both slots of the first substitution:
`V_{ns}-g = s⁻¹⟨Θp,(I-U_s)p⟩+⟨Θz,Ū_s p⟩-⟨Θp,(I-Ū_s)z⟩-⟨Θz,𝒯_s z⟩`. -/
theorem physical_two_slot_identity (hn : 0<n) {p : Phase n M → ℝ} (hp : HasTemperateGrowth p)
    {s : ℝ≥0} (hs : 0<s) :
    let T : ℝ≥0 := n*s
    let V := (∫ z : PreparedSample n M,(recordQ ν g ε T (microPath ν g ε 0 z))^2 ∂P)/(2*area M*(T:ℝ))
    V-trialIntercept ν g ε p=
      (s:ℝ)⁻¹*((∫ x,thetaReverse p x*p x ∂G)-transitPair ν g ε (thetaReverse p) p s)
      +(s:ℝ)⁻¹*(∫ r in (0:ℝ)..s,transitPair ν g ε (thetaReverse (transitTrialResidual ν g ε p)) p r)
      -((∫ x,thetaReverse p x*transitTrialResidual ν g ε p x ∂G)-
          (s:ℝ)⁻¹*(∫ r in (0:ℝ)..s,transitPair ν g ε (thetaReverse p) (transitTrialResidual ν g ε p) r))
      -∫ r in (0:ℝ)..s,(1-r/(s:ℝ))*
          transitPair ν g ε (thetaReverse (transitTrialResidual ν g ε p)) (transitTrialResidual ν g ε p) r := by
  have hs' : 0<(s:ℝ) := hs
  have tz := transit_trial_residual_temperate ν g ε hp
  have tL := physical_trial_generator_temperate ν g ε 0 hp
  have tΘp := thetaReverse_temperate hp
  have tΘz := thetaReverse_temperate tz
  have tΘL := thetaReverse_temperate tL
  have cont : ∀ {a f : Phase n M → ℝ}, HasTemperateGrowth a → HasTemperateGrowth f →
      Continuous (transitPair ν g ε a f) := fun ha hf => transit_pair_continuous hν hg hε hn ha hf
  have base := physical_finite_slab_record_identity hν hg hε hn hp hs
  have lag (f : Phase n M → ℝ) (hf : HasTemperateGrowth f) :
      transitLag ν g ε f=transitPair ν g ε transitSource f :=
    funext fun r => physical_lag_micro_pair hν hg hε hn (physical_trial_L2 hν hg hε hf) r
  rw [lag p hp,lag _ tz] at base
  -- First slot of the preparation term: `⟨B,Ū_s p⟩`.
  have s1 : (∫ r in (0:ℝ)..s,transitPair ν g ε transitSource p r)=
      (∫ r in (0:ℝ)..s,transitPair ν g ε (thetaReverse (transitTrialResidual ν g ε p)) p r)-
        (transitPair ν g ε (thetaReverse p) p s-∫ x,thetaReverse p x*p x ∂G) := by
    have split (r : ℝ) : transitPair ν g ε transitSource p r=
        transitPair ν g ε (thetaReverse (transitTrialResidual ν g ε p)) p r-
          (n:ℝ)*transitPair ν g ε (thetaReverse p) (generator ν g ε 0 p) r := by
      rw [transit_pair_source_split hν hg hε hn hp hp r,
        transit_pair_reverse hν hg hε hn tL.1.continuous.measurable hp.1.continuous.measurable r]
    simp_rw [split]
    have i1 : IntervalIntegrable (fun r => transitPair ν g ε (thetaReverse (transitTrialResidual ν g ε p)) p r)
      volume 0 (s:ℝ) := (cont tΘz hp).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun r => (n:ℝ)*transitPair ν g ε (thetaReverse p) (generator ν g ε 0 p) r)
      volume 0 (s:ℝ) := (continuous_const.mul (cont tΘp tL)).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub i1 i2,intervalIntegral.integral_const_mul,
      transit_pair_dynkin hν hg hε hn tΘp.1.continuous.measurable (physical_trial_L2 hν hg hε tΘp) hp hs'.le]
  -- Second slot of the residual term: `⟨B,𝒯_s z⟩`.
  have s2 : (∫ r in (0:ℝ)..s,(1-r/(s:ℝ))*transitPair ν g ε transitSource (transitTrialResidual ν g ε p) r)=
      (∫ r in (0:ℝ)..s,(1-r/(s:ℝ))*
          transitPair ν g ε (thetaReverse (transitTrialResidual ν g ε p)) (transitTrialResidual ν g ε p) r)+
        ((∫ x,thetaReverse p x*transitTrialResidual ν g ε p x ∂G)-
          (s:ℝ)⁻¹*(∫ r in (0:ℝ)..s,transitPair ν g ε (thetaReverse p) (transitTrialResidual ν g ε p) r)) := by
    let z := transitTrialResidual ν g ε p
    let L := generator ν g ε 0 p
    let w := fun r : ℝ => 1-r/(s:ℝ)
    have hw : Continuous w := continuous_const.sub (continuous_id.div_const _)
    have split (r : ℝ) : w r*transitPair ν g ε transitSource z r=
        w r*transitPair ν g ε (thetaReverse z) z r-(n:ℝ)*(w r*transitPair ν g ε (thetaReverse z) L r) := by
      rw [transit_pair_source_split hν hg hε hn hp tz r,
        transit_pair_reverse hν hg hε hn tL.1.continuous.measurable tz.1.continuous.measurable r]; ring
    change (∫ r in (0:ℝ)..s,w r*transitPair ν g ε transitSource z r)=
      (∫ r in (0:ℝ)..s,w r*transitPair ν g ε (thetaReverse z) z r)+
        ((∫ x,thetaReverse p x*z x ∂G)-(s:ℝ)⁻¹*(∫ r in (0:ℝ)..s,transitPair ν g ε (thetaReverse p) z r))
    simp_rw [split]
    have i1 : IntervalIntegrable (fun r => w r*transitPair ν g ε (thetaReverse z) z r) volume 0 (s:ℝ) :=
      (hw.mul (cont tΘz tz)).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun r => (n:ℝ)*(w r*transitPair ν g ε (thetaReverse z) L r)) volume 0 (s:ℝ) :=
      (continuous_const.mul (hw.mul (cont tΘz tL))).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub i1 i2,intervalIntegral.integral_const_mul]
    have hC (u : ℝ) : ‖transitPair ν g ε (thetaReverse z) L u‖≤gibbsNorm ν g ε (thetaReverse z)*gibbsNorm ν g ε L :=
      transit_pair_bound hν hg hε hn tΘz.1.continuous.measurable (physical_trial_L2 hν hg hε tΘz)
        tL.1.continuous.measurable (physical_trial_L2 hν hg hε tL) u
    have tri := transit_triangle_as_prefix (cont tΘz tL).measurable hC hs'
    change (∫ r in (0:ℝ)..s,w r*transitPair ν g ε (thetaReverse z) L r)=_ at tri
    have pre : EqOn (fun r => (n:ℝ)*∫ u in (0:ℝ)..r,transitPair ν g ε (thetaReverse z) L u)
        (fun r => transitPair ν g ε (thetaReverse p) z r-∫ x,thetaReverse p x*z x ∂G) (uIcc 0 (s:ℝ)) := by
      intro r hr
      have hr0 : 0≤r := ((uIcc_of_le hs'.le) ▸ hr).1
      dsimp only
      rw [transit_pair_dynkin hν hg hε hn tΘz.1.continuous.measurable (physical_trial_L2 hν hg hε tΘz) hp hr0,
        transit_pair_reverse hν hg hε hn tz.1.continuous.measurable hp.1.continuous.measurable r,
        gibbs_pair_reverse hν hg hε hn tz.1.continuous.measurable hp.1.continuous.measurable]
    have e : (n:ℝ)*(∫ r in (0:ℝ)..s,∫ u in (0:ℝ)..r,transitPair ν g ε (thetaReverse z) L u)=
        (∫ r in (0:ℝ)..s,transitPair ν g ε (thetaReverse p) z r)-(s:ℝ)*∫ x,thetaReverse p x*z x ∂G := by
      rw [←intervalIntegral.integral_const_mul,intervalIntegral.integral_congr pre,
        intervalIntegral.integral_sub ((cont tΘp tz).intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    have e' : (n:ℝ)*((s:ℝ)⁻¹*(∫ r in (0:ℝ)..s,∫ u in (0:ℝ)..r,transitPair ν g ε (thetaReverse z) L u))=
        (s:ℝ)⁻¹*(∫ r in (0:ℝ)..s,transitPair ν g ε (thetaReverse p) z r)-∫ x,thetaReverse p x*z x ∂G := by
      rw [mul_left_comm,e,mul_sub,←mul_assoc,inv_mul_cancel₀ hs'.ne',one_mul]
    rw [tri,e']
    ring
  dsimp only at base ⊢
  rw [base,s1,s2]
  ring

/-- **Paper (record), first inequality.** Since `‖U_r‖≤1` and `‖𝒯_s‖≤s/2`,
`|V_{ns}-g|≤2‖p‖²/s+3‖p‖‖z‖+s‖z‖²/2`. -/
theorem physical_two_slot_record (hn : 0<n) {p : Phase n M → ℝ} (hp : HasTemperateGrowth p)
    {s : ℝ≥0} (hs : 0<s) :
    let T : ℝ≥0 := n*s
    let V := (∫ z : PreparedSample n M,(recordQ ν g ε T (microPath ν g ε 0 z))^2 ∂P)/(2*area M*(T:ℝ))
    |V-trialIntercept ν g ε p|≤
      2*gibbsNorm ν g ε p^2/(s:ℝ)+3*gibbsNorm ν g ε p*gibbsNorm ν g ε (transitTrialResidual ν g ε p)+
        (s:ℝ)*gibbsNorm ν g ε (transitTrialResidual ν g ε p)^2/2 := by
  have hs' : 0<(s:ℝ) := hs
  have tz := transit_trial_residual_temperate ν g ε hp
  have id := physical_two_slot_identity hν hg hε hn hp hs
  dsimp only at id ⊢
  rw [id]
  -- `‖U_r‖≤1` together with `‖Θa‖=‖a‖`.
  have pb {a f : Phase n M → ℝ} (ha : HasTemperateGrowth a) (hf : HasTemperateGrowth f) (r : ℝ) :
      |transitPair ν g ε (thetaReverse a) f r|≤gibbsNorm ν g ε a*gibbsNorm ν g ε f := by
    have ta := thetaReverse_temperate ha
    have h := transit_pair_bound hν hg hε hn ta.1.continuous.measurable (physical_trial_L2 hν hg hε ta)
      hf.1.continuous.measurable (physical_trial_L2 hν hg hε hf) r
    rwa [gibbsNorm_thetaReverse ha.1.continuous.measurable] at h
  have zb {a f : Phase n M → ℝ} (ha : HasTemperateGrowth a) (hf : HasTemperateGrowth f) :
      |∫ x,thetaReverse a x*f x ∂G|≤gibbsNorm ν g ε a*gibbsNorm ν g ε f := by
    rw [←transit_pair_zero hν hg hε (thetaReverse_temperate ha).1.continuous.measurable hf.1.continuous.measurable]
    exact pb ha hf 0
  have avg {a f : Phase n M → ℝ} (ha : HasTemperateGrowth a) (hf : HasTemperateGrowth f) :
      |(s:ℝ)⁻¹*(∫ r in (0:ℝ)..s,transitPair ν g ε (thetaReverse a) f r)|≤gibbsNorm ν g ε a*gibbsNorm ν g ε f := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=(s:ℝ))
      (f:=transitPair ν g ε (thetaReverse a) f) (fun r _ => pb ha hf r)
    rw [sub_zero,abs_of_pos hs',Real.norm_eq_abs] at h
    rw [abs_mul,abs_of_pos (inv_pos.mpr hs')]
    calc (s:ℝ)⁻¹*|∫ r in (0:ℝ)..s,transitPair ν g ε (thetaReverse a) f r|
        ≤ (s:ℝ)⁻¹*(gibbsNorm ν g ε a*gibbsNorm ν g ε f*s) :=
          mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hs'.le)
      _ = _ := by field_simp
  -- `‖𝒯_s‖≤∫_0^s(1-r/s)dr=s/2`.
  have tri : |∫ r in (0:ℝ)..s,(1-r/(s:ℝ))*transitPair ν g ε (thetaReverse (transitTrialResidual ν g ε p))
      (transitTrialResidual ν g ε p) r|≤(s:ℝ)*gibbsNorm ν g ε (transitTrialResidual ν g ε p)^2/2 := by
    let Nz := gibbsNorm ν g ε (transitTrialResidual ν g ε p)
    have h := intervalIntegral.norm_integral_le_of_norm_le (μ:=volume) hs'.le
      (f:=fun r => (1-r/(s:ℝ))*transitPair ν g ε (thetaReverse (transitTrialResidual ν g ε p))
        (transitTrialResidual ν g ε p) r) (g:=fun r => (1-r/(s:ℝ))*(Nz*Nz))
      (ae_of_all _ fun r hr => by
        have w : 0≤1-r/(s:ℝ) := sub_nonneg.mpr ((div_le_one hs').mpr hr.2)
        rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg w]
        exact mul_le_mul_of_nonneg_left (pb tz tz r) w)
      ((by fun_prop : Continuous fun r : ℝ => (1-r/(s:ℝ))*(Nz*Nz)).intervalIntegrable _ _)
    have e : (∫ r in (0:ℝ)..s,(1-r/(s:ℝ))*(Nz*Nz))=(s:ℝ)*Nz^2/2 := by
      have i : IntervalIntegrable (fun x : ℝ => x/(s:ℝ)) volume 0 (s:ℝ) :=
        (continuous_id.div_const _).intervalIntegrable _ _
      rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_sub intervalIntegrable_const i,
        intervalIntegral.integral_div,integral_id,
        intervalIntegral.integral_const,smul_eq_mul]
      field_simp; ring
    rw [←Real.norm_eq_abs]; exact h.trans_eq e
  have hi : 0<(s:ℝ)⁻¹ := inv_pos.mpr hs'
  have a1 := abs_le.mp (zb hp hp)
  have a2 := abs_le.mp (pb hp hp s)
  have b1 : |(s:ℝ)⁻¹*((∫ x,thetaReverse p x*p x ∂G)-transitPair ν g ε (thetaReverse p) p s)|≤
      (s:ℝ)⁻¹*(2*gibbsNorm ν g ε p^2) := by
    rw [abs_mul,abs_of_pos hi]
    apply mul_le_mul_of_nonneg_left _ hi.le
    apply abs_le.mpr; constructor <;> nlinarith only [a1,a2]
  have b1' := abs_le.mp b1
  have a3 := abs_le.mp (avg tz hp)
  have a4 := abs_le.mp (zb hp tz)
  have a5 := abs_le.mp (avg hp tz)
  have a6 := abs_le.mp tri
  have e1 : 2*gibbsNorm ν g ε p^2/(s:ℝ)=(s:ℝ)⁻¹*(2*gibbsNorm ν g ε p^2) := by ring
  have e2 : 3*gibbsNorm ν g ε p*gibbsNorm ν g ε (transitTrialResidual ν g ε p)=
      3*(gibbsNorm ν g ε p*gibbsNorm ν g ε (transitTrialResidual ν g ε p)) := by ring
  have e3 : gibbsNorm ν g ε (transitTrialResidual ν g ε p)*gibbsNorm ν g ε p=
      gibbsNorm ν g ε p*gibbsNorm ν g ε (transitTrialResidual ν g ε p) := by ring
  apply abs_le.mpr; constructor <;> linarith only [b1',a3,a4,a5,a6,e1,e2,e3]

omit hν hg hε in
/-- **Paper (record), second inequality**, for any bounds `‖p‖≤C`,
`‖z‖≤Cδ` supplied by Estimate 4.1. -/
theorem two_slot_record_scale {Np Nz C δ s : ℝ} (np : 0≤Np) (nz : 0≤Nz) (hp : Np≤C) (hz : Nz≤C*δ)
    (hs : 0<s) :
    2*Np^2/s+3*Np*Nz+s*Nz^2/2≤3*C^2*(s⁻¹+δ+s*δ^2) := by
  have c0 : 0≤C := np.trans hp
  have a1 : Np^2≤C^2 := pow_le_pow_left₀ np hp 2
  have a2 : Np*Nz≤C*(C*δ) := mul_le_mul hp hz nz c0
  have a3 : Nz^2≤(C*δ)^2 := pow_le_pow_left₀ nz hz 2
  have hi : 0≤s⁻¹ := inv_nonneg.mpr hs.le
  have h1 : Np^2*s⁻¹≤C^2*s⁻¹ := mul_le_mul_of_nonneg_right a1 hi
  have h3 : s*Nz^2≤s*(C*δ)^2 := mul_le_mul_of_nonneg_left a3 hs.le
  have p1 : 0≤C^2*s⁻¹ := by positivity
  have p3 : 0≤C^2*(s*δ^2) := by positivity
  have e1 : 2*Np^2/s=2*(Np^2*s⁻¹) := by ring
  have e3 : s*(C*δ)^2=C^2*(s*δ^2) := by ring
  rw [e1]; nlinarith only [h1,a2,h3,p1,p3,e3]

/-- **Paper (budget)** on the original finite slab. For every `1≤a≤s≤b`,
the bath and every section satisfy
`|J-𝒢|+|F-𝒢|≤(K_store+6C²)(a^{-1/2}+δ+bδ²)+2|g-𝒢|`.
The constant `K_store` is the storage constant of M1. Nothing here depends
on `n`, `M` or `ε∈[0,1]`. -/
theorem physical_two_slot_budget (hε1 : ε≤1) (hn : 0<n) {p : Phase n M → ℝ} (hp : HasTemperateGrowth p)
    {C δ : ℝ} (hδ : 0≤δ) (hNp : gibbsNorm ν g ε p≤C)
    (hNz : gibbsNorm ν g ε (transitTrialResidual ν g ε p)≤C*δ) (𝒢 : ℝ) {a b : ℝ} (ha : 1≤a)
    (s : ℝ≥0) (has : a≤(s:ℝ)) (hsb : (s:ℝ)≤b) :
    let T : ℝ≥0 := n*s
    let E := (transitStorageConstant ν g+6*C^2)*(1/Real.sqrt a+δ+b*δ^2)+2*|trialIntercept ν g ε p-𝒢|
    (|deriv (meanPhysicalHeat n M ν g ε T) 0/(area M*(T:ℝ))-𝒢|+
        |(∫ z,(recordQ ν g ε T (microPath ν g ε 0 z))^2 ∂P)/(2*area M*(T:ℝ))-𝒢|≤E) ∧
      ∀ j : Fin n,
        |deriv (meanPlaneHeat n M ν g ε j T) 0/(area M*(T:ℝ))-𝒢|+
          |(∫ z,(planeHeat g j T (microPath ν g ε 0 z))^2 ∂P)/(2*area M*(T:ℝ))-𝒢|≤E := by
  intro T E
  let V := (∫ z,(recordQ ν g ε T (microPath ν g ε 0 z))^2 ∂P)/(2*area M*(T:ℝ))
  let I := trialIntercept ν g ε p
  let K := transitStorageConstant ν g
  have ha0 : 0<a := lt_of_lt_of_le zero_lt_one ha
  have hs0 : 0<(s:ℝ) := ha0.trans_le has
  have hs1 : 1≤(s:ℝ) := ha.trans has
  have hsN : 0<s := NNReal.coe_pos.mp hs0
  have k0 : 0≤K := by dsimp only [K,transitStorageConstant]; positivity
  have c2 : 0≤C^2 := sq_nonneg C
  have hqa : 0<Real.sqrt a := Real.sqrt_pos.mpr ha0
  -- (record) with Estimate 4.1 inserted.
  have hrec : |V-I|≤3*C^2*((s:ℝ)⁻¹+δ+(s:ℝ)*δ^2) :=
    (physical_two_slot_record hν hg hε hn hp hsN).trans
      (two_slot_record_scale (gibbsNorm_nonneg _) (gibbsNorm_nonneg _) hNp hNz hs0)
  have inv : (s:ℝ)⁻¹≤1/Real.sqrt a := by
    rw [←one_div]
    apply one_div_le_one_div_of_le hqa
    apply Real.sqrt_le_iff.mpr ⟨hs0.le,_⟩
    nlinarith only [has,hs1]
  have sb : (s:ℝ)*δ^2≤b*δ^2 := mul_le_mul_of_nonneg_right hsb (sq_nonneg δ)
  have rec' : |V-I|≤3*C^2*(1/Real.sqrt a+δ+b*δ^2) :=
    hrec.trans (mul_le_mul_of_nonneg_left (by linarith only [inv,sb]) (by positivity))
  have pos1 : 0≤K*δ := mul_nonneg k0 hδ
  have pos2 : 0≤K*(b*δ^2) := mul_nonneg k0 (mul_nonneg (hs0.le.trans hsb) (sq_nonneg δ))
  have hE : E=K*(1/Real.sqrt a)+K*δ+K*(b*δ^2)+6*C^2*(1/Real.sqrt a+δ+b*δ^2)+2*|I-𝒢| := by
    dsimp only [E,K,I]; ring
  have rr := abs_le.mp rec'
  -- Each reading differs from the bath second moment `V` by the storage error.
  have reading (x y : ℝ) (hxy : |x-V|+|y-V|≤K/Real.sqrt (s:ℝ)) : |x-𝒢|+|y-𝒢|≤E := by
    have d : K/Real.sqrt (s:ℝ)≤K*(1/Real.sqrt a) := by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_left k0 hqa (Real.sqrt_le_sqrt has)
    have t1 := abs_sub_le x V 𝒢
    have t2 := abs_sub_le y V 𝒢
    have t3 := abs_sub_le V I 𝒢
    rw [hE]
    linarith only [hxy,d,t1,t2,t3,rec',pos1,pos2]
  constructor
  · obtain ⟨hJ,hV⟩ := physical_transit_triangle (M:=M) hν hg hε hn hsN
    apply reading
    have e : deriv (meanPhysicalHeat n M ν g ε T) 0/(area M*(T:ℝ))=V := hJ.trans hV.symm
    show |deriv (meanPhysicalHeat n M ν g ε T) 0/(area M*(T:ℝ))-V|+|V-V|≤_
    rw [e,sub_self,abs_zero,add_zero]
    exact div_nonneg k0 (Real.sqrt_nonneg _)
  · intro j
    apply reading
    exact physical_transit_plane_error hν hg hε hε1 j s hs1

end

/-! ## The observation limit along slab sequences

The paper's proof of (main) inserts Estimate 4.1 into (budget). The estimate
is the deliverable of M3/M4; here it is an explicit hypothesis interface
carrying exactly what §4.2 uses. -/

noncomputable section

/-- The degree cut (cut): `k=⌊(log n)^{1/11}/log(2+log n)⌋`. -/
def cutDegree (n : ℕ) : ℕ := ⌊Real.log n^((1:ℝ)/11)/Real.log (2+Real.log n)⌋₊

/-- `δ_n=e^{-bk}`. -/
def cutError (b : ℝ) (n : ℕ) : ℝ := Real.exp (-(b*cutDegree n))

theorem cutError_nonneg (b : ℝ) (n : ℕ) : 0≤cutError b n := (Real.exp_pos _).le

private theorem cut_exponent_le {b β L : ℝ} (hb : 0<b) (hL : 1≤L)
    (hs : Real.log (2+L)/L^(1/11-β)<b) :
    L^β-2*b*(⌊L^((1:ℝ)/11)/Real.log (2+L)⌋₊:ℝ)≤-L^β+2*b := by
  have hL0 : 0<L := by linarith
  have hl2 : 0<Real.log (2+L) := Real.log_pos (by linarith)
  have hpγ : 0<L^(1/11-β) := Real.rpow_pos_of_pos hL0 _
  have hpβ : 0<L^β := Real.rpow_pos_of_pos hL0 _
  set x := L^((1:ℝ)/11)/Real.log (2+L) with hxd
  have hk : x-1≤(⌊x⌋₊:ℝ) := by have := Nat.lt_floor_add_one x; linarith
  have hs' : Real.log (2+L)<b*L^(1/11-β) := by rw [div_lt_iff₀ hpγ] at hs; linarith
  have hxdef : x*Real.log (2+L)=L^β*L^(1/11-β) := by
    rw [hxd,div_mul_cancel₀ _ hl2.ne',←Real.rpow_add hL0]; congr 1; ring
  have hx : 2*L^β≤2*b*x := by
    have hx' : x=L^β*L^(1/11-β)/Real.log (2+L) := by rw [eq_div_iff hl2.ne',hxdef]
    rw [hx',mul_div_assoc',le_div_iff₀ hl2]
    nlinarith only [mul_lt_mul_of_pos_left hs' hpβ]
  nlinarith only [hx,hk,hb]

/-- For `0<β<1/11` one has `(log n)^β=o(k)`, hence `δ_n² exp((log n)^β)→0`. -/
theorem cut_window_vanishes {b β : ℝ} (hb : 0<b) (hβ0 : 0<β) (hβ : β<1/11) :
    Tendsto (fun n : ℕ => Real.exp (Real.log n^β)*cutError b n^2) atTop (𝓝 0) := by
  have hγ : 0<1/11-β := by linarith
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  -- `log(2+L)/L^γ→0`.
  have small : Tendsto (fun L : ℝ => Real.log (2+L)/L^(1/11-β)) atTop (𝓝 0) := by
    have l1 : Tendsto (fun L : ℝ => Real.log L/L^(1/11-β)) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop hγ).tendsto_div_nhds_zero
    have l2 : Tendsto (fun L : ℝ => Real.log 3/L^(1/11-β)) atTop (𝓝 0) := by
      have h := (tendsto_rpow_atTop hγ).inv_tendsto_atTop.const_mul (Real.log 3)
      rw [mul_zero] at h
      exact h.congr fun L => by simp [div_eq_mul_inv]
    have l3 := l2.add l1
    rw [add_zero] at l3
    refine squeeze_zero' ?_ ?_ l3
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with L hL
      exact div_nonneg (Real.log_nonneg (by linarith)) (Real.rpow_nonneg hL _)
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with L hL
      have hp : 0<L^(1/11-β) := Real.rpow_pos_of_pos (by linarith) _
      rw [←add_div]
      apply div_le_div_of_nonneg_right _ hp.le
      rw [←Real.log_mul (x:=3) (y:=L) (by norm_num) (by linarith : (0:ℝ)<L).ne']
      exact Real.log_le_log (by linarith) (by linarith)
  -- The exponent tends to `-∞`.
  have expo : Tendsto (fun n : ℕ => Real.log n^β-2*b*cutDegree n) atTop atBot := by
    have big : Tendsto (fun n : ℕ => -Real.log n^β+2*b) atTop atBot :=
      tendsto_atBot_add_const_right _ _ (tendsto_neg_atTop_atBot.comp ((tendsto_rpow_atTop hβ0).comp hlog))
    refine tendsto_atBot_mono' _ ?_ big
    filter_upwards [hlog.eventually ((small.eventually (gt_mem_nhds hb)).and (eventually_ge_atTop (1:ℝ)))]
      with n ⟨hs,hL⟩
    exact cut_exponent_le hb hL hs
  have e (n : ℕ) : Real.exp (Real.log n^β)*cutError b n^2=Real.exp (Real.log n^β-2*b*cutDegree n) := by
    unfold cutError; rw [←Real.exp_nat_mul,←Real.exp_add]; congr 1; push_cast; ring
  simp_rw [e]
  exact Real.tendsto_exp_atBot.comp expo

/-- What §4.2 uses from Estimate 4.1 along a sequence of slabs `(N k, Ms k)`
with coupling `eps k`: for all large `k` a smooth temperate trial `p k`
(in the paper, the centred polynomial `p_n`) with `‖p‖≤C`,
`‖B-𝒦p‖≤Cδ_n`, and `g_n=1/2-⟨B,p_n⟩→𝒢`. The bounds on `Xp` and
`Π₂z=0` from (p) are not used in §4.2. -/
structure PoissonApproximation (ν g : ℝ) (N Ms : ℕ → ℕ) [∀ k, NeZero (Ms k)] (eps : ℕ → ℝ)
    (b C 𝒢 : ℝ) where
  trial : ∀ k, Phase (N k) (Ms k) → ℝ
  temperate : ∀ k, HasTemperateGrowth (trial k)
  norm_trial : ∀ᶠ k in atTop, gibbsNorm ν g (eps k) (trial k)≤C
  norm_residual : ∀ᶠ k in atTop,
    gibbsNorm ν g (eps k) (transitTrialResidual ν g (eps k) (trial k))≤C*cutError b (N k)
  intercept : Tendsto (fun k => trialIntercept ν g (eps k) (trial k)) atTop (𝓝 𝒢)

/-- **Observation limit (main) from (budget)**, conditional only on the
Estimate 4.1 interface. Uniformly over observation windows
`lo k≤s≤exp((log n)^β)` with `lo k→∞`, both readings of the bath and of
every section converge to `𝒢`. -/
theorem physical_observation_limit {ν g : ℝ} (hν : 0<ν) (hg : 0≤g) {N Ms : ℕ → ℕ} [∀ k, NeZero (Ms k)]
    {eps : ℕ → ℝ} (hN : Tendsto N atTop atTop) (heps : ∀ᶠ k in atTop, 0≤eps k ∧ eps k≤1)
    {b C 𝒢 β : ℝ} (hb : 0<b) (hβ0 : 0<β) (hβ : β<1/11)
    (A : PoissonApproximation ν g N Ms eps b C 𝒢) {lo : ℕ → ℝ} (hlo : Tendsto lo atTop atTop) :
    ∀ η>0, ∀ᶠ k in atTop, ∀ s : ℝ≥0, lo k≤(s:ℝ) → (s:ℝ)≤Real.exp (Real.log (N k)^β) →
      let T : ℝ≥0 := N k*s
      let Pk := preparedLaw (N k) (Ms k) ν g (eps k)
      (|deriv (meanPhysicalHeat (N k) (Ms k) ν g (eps k) T) 0/(area (Ms k)*(T:ℝ))-𝒢|+
          |(∫ z,(recordQ ν g (eps k) T (microPath ν g (eps k) 0 z))^2 ∂Pk)/(2*area (Ms k)*(T:ℝ))-𝒢|≤η) ∧
        ∀ j : Fin (N k),
          |deriv (meanPlaneHeat (N k) (Ms k) ν g (eps k) j T) 0/(area (Ms k)*(T:ℝ))-𝒢|+
            |(∫ z,(planeHeat g j T (microPath ν g (eps k) 0 z))^2 ∂Pk)/(2*area (Ms k)*(T:ℝ))-𝒢|≤η := by
  intro η hη
  let K := transitStorageConstant ν g
  let δ := fun k => cutError b (N k)
  let W := fun k => Real.exp (Real.log (N k)^β)
  let E := fun k => (K+6*C^2)*(1/Real.sqrt (lo k)+δ k+W k*δ k^2)+
    2*|trialIntercept ν g (eps k) (A.trial k)-𝒢|
  have wδ : Tendsto (fun k => W k*δ k^2) atTop (𝓝 0) := (cut_window_vanishes hb hβ0 hβ).comp hN
  have δ0 : Tendsto δ atTop (𝓝 0) := by
    have sq : Tendsto (fun k => δ k^2) atTop (𝓝 0) := by
      refine squeeze_zero (fun k => sq_nonneg _) (fun k => ?_) wδ
      have hw : 1≤W k := Real.one_le_exp (Real.rpow_nonneg (Real.log_natCast_nonneg _) _)
      nlinarith only [hw,sq_nonneg (δ k)]
    have h := sq.sqrt
    simp only [Real.sqrt_zero] at h
    refine h.congr fun k => ?_
    exact Real.sqrt_sq (cutError_nonneg b _)
  have l0 : Tendsto (fun k => 1/Real.sqrt (lo k)) atTop (𝓝 0) := by
    exact Tendsto.congr (fun k => by simp [one_div]) (Real.tendsto_sqrt_atTop.comp hlo).inv_tendsto_atTop
  have g0 : Tendsto (fun k => 2*|trialIntercept ν g (eps k) (A.trial k)-𝒢|) atTop (𝓝 0) := by
    have h := ((A.intercept.sub_const 𝒢).abs).const_mul 2
    rwa [sub_self,abs_zero,mul_zero] at h
  have E0 : Tendsto E atTop (𝓝 0) := by
    have h := (((l0.add δ0).add wδ).const_mul (K+6*C^2)).add g0
    rw [show (K+6*C^2)*((0+0)+0)+0=(0:ℝ) by ring] at h
    exact h
  filter_upwards [E0.eventually (gt_mem_nhds hη),hlo.eventually (eventually_ge_atTop 1),
    hN.eventually (eventually_gt_atTop 0),heps,A.norm_trial,A.norm_residual] with k hE ha hn he hp hz
  intro s has hsb
  have bud := physical_two_slot_budget (M:=Ms k) hν hg he.1 he.2 hn (A.temperate k) (cutError_nonneg b _)
    hp hz 𝒢 ha s has hsb
  dsimp only at bud ⊢
  have hE' : (K+6*C^2)*(1/Real.sqrt (lo k)+δ k+W k*δ k^2)+
      2*|trialIntercept ν g (eps k) (A.trial k)-𝒢|≤η := (show E k<η from hE).le
  exact ⟨bud.1.trans hE',fun j => (bud.2 j).trans hE'⟩

end
end SlabHeat3D
