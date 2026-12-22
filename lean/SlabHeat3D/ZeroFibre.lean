import SlabHeat3D.CollisionDecomp

/-! # M3, Lemma le:return-positive: the return at total momentum zero

Paper (proof of Lemma le:return-positive): "At `p=0` the full
compression integrated up to `H` tends in norm, as `H→∞`, to `𝒜`: the
multiplication gives `2λ` by Lemma le:lambda, and simultaneous reversal of
signs and wave vectors cancels the sine parts, leaving the cosine and the
polarized form (eq:form)."

The cross part of the continuum return at `p=0` is a sum of the operators
`crossOpC(e^{±iuΩ}/Ω,e^{±iuΩ}/Ω,e^{±iuΩ}/Ω²,e^{±iuΩ}/Ω²)` with
reflections. Its balanced (two-and-two) sign patterns are exactly
`(9/16)` times the fixed-time cross operator `crossTimeOp`; the remaining
patterns have phases that never vanish.
-/

namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology Finset
open scoped Real Topology ComplexConjugate InnerProductSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

variable {ν : ℝ}
local notation "H" => Lp ℂ 2 waveLaw
local notation "R" => (waveReflect : H →L[ℂ] H)

theorem testedC_even (p : 0<ν) (s r : Bool) (u : ℝ) : testedC p s r u=testedC p s false u := by
  ext y; cases r
  · rfl
  · simp only [testedC_apply,wrefl,if_true,Bool.false_eq_true,if_false,legPhase]
    rw [show ((0:ℝ),-y)=reverseWave (0,y) from rfl,reverse_frequency]

theorem freeC_even (p : 0<ν) (s r : Bool) (u : ℝ) : freeC p s r u=freeC p s false u := by
  ext y; cases r
  · rfl
  · simp only [freeC_apply,wrefl,if_true,Bool.false_eq_true,if_false,bareWeightedLeg,legPhase]
    rw [show ((0:ℝ),-y)=reverseWave (0,y) from rfl,reverse_frequency]

/-- The basic operator with leg signs `a,b` (tested) and `c,d` (free). -/
def atom (p : 0<ν) (u : ℝ) (a b c d : Bool) : H →L[ℂ] H :=
  crossOpC (testedC p a false u) (testedC p b false u) (freeC p c false u) (freeC p d false u)

theorem wconv_comm (φ ψ : SlabWave → ℂ) : wconv φ ψ=wconv ψ φ := by
  funext w
  unfold wconv
  have m : MeasurePreserving (MeasurableEquiv.subLeft w : SlabWave ≃ᵐ SlabWave) waveLaw waveLaw := by
    have := (measurePreserving_add_right waveLaw w).comp wave_neg_preserving
    convert this using 1; funext z; change w-z=-z+w; abel
  rw [←m.integral_comp' (fun z => ψ z*φ (w-z))]
  change ∫ z,φ z*ψ (w-z) ∂waveLaw=∫ z,ψ (w-z)*φ (w-(w-z)) ∂waveLaw
  simp only [sub_sub_cancel]
  exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)

theorem atom_swap (p : 0<ν) (u : ℝ) (a b c d : Bool) : atom p u a b c d=atom p u a b d c := by
  unfold atom
  rw [crossOpC_eq,crossOpC_eq]
  have e : wconv (freeC p c false u) (freeC p d false u)=wconv (freeC p d false u) (freeC p c false u) :=
    wconv_comm _ _
  simp_rw [e]

theorem atom_def (p : 0<ν) (u : ℝ) (a b c d : Bool) :
    crossOpC (testedC p a false u) (testedC p b false u) (freeC p c false u) (freeC p d false u)=atom p u a b c d :=
  rfl

/-- **The fixed-time cross operator in basic operators.** Each sign `σ`
contributes the same-sign pairs `(0,1),(1,0),(2,3),(3,2)` and the eight
mixed pairs. -/
theorem cross_time_atoms (p : 0<ν) (u : ℝ) :
    crossTimeOp p u=∑ σ : Bool,(atom p u σ σ (!σ) (!σ)+R*atom p u (!σ) (!σ) σ σ*R-
      (2:ℂ)•(atom p u σ (!σ) σ (!σ)*R)-(2:ℂ)•(R*atom p u (!σ) σ σ (!σ))) := by
  unfold crossTimeOp pairOpU
  simp only [Finset.sum_erase_eq_sub (Finset.mem_univ _),Fin.sum_univ_four,testedC_even p,freeC_even p,atom_def]
  simp (config := {decide := true}) only [sg,collisionSigns,otherLo,otherHi,reflOp,pairCoef,waveSign,
    Fintype.sum_bool,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,
    Matrix.head_cons,Matrix.tail_cons,if_true,if_false,Bool.not_true,Bool.not_false,one_mul,mul_one,
    Bool.false_eq_true]
  push_cast
  module

/-- **The cross part of the return at total momentum zero**, symmetrized in
the sign of the propagation (the reversal of signs and wave vectors). The
legs `e^{±iuΩ}/Ω` are tested, the two free legs `e^{±iuΩ}/Ω²` come from
the two `cos(uΩ)/Ω²` position correlations. -/
def zeroCross (p : 0<ν) (u : ℝ) : H →L[ℂ] H :=
  (-(9/16):ℂ)•∑ σ : Bool,∑ s₁ : Bool,∑ s₂ : Bool,
    (atom p u (!σ) σ s₁ s₂*R-atom p u (!σ) (!σ) s₁ s₂-R*atom p u σ σ s₁ s₂*R+R*atom p u σ (!σ) s₁ s₂)

/-- The unbalanced (three-one and four-zero) sign patterns. -/
def zeroRem (p : 0<ν) (u : ℝ) : H →L[ℂ] H :=
  (-(9/16):ℂ)•∑ σ : Bool,
    (atom p u (!σ) σ σ σ*R+atom p u (!σ) σ (!σ) (!σ)*R-atom p u (!σ) (!σ) (!σ) (!σ)-
      atom p u (!σ) (!σ) σ (!σ)-atom p u (!σ) (!σ) (!σ) σ-R*atom p u σ σ σ σ*R-
      R*atom p u σ σ σ (!σ)*R-R*atom p u σ σ (!σ) σ*R+R*atom p u σ (!σ) σ σ+R*atom p u σ (!σ) (!σ) (!σ))

/-- **Balanced patterns are the collision cross operator.** -/
theorem zero_cross_split (p : 0<ν) (u : ℝ) :
    zeroCross p u=(9/16:ℂ)•crossTimeOp p u+zeroRem p u := by
  rw [cross_time_atoms]
  unfold zeroCross zeroRem
  simp only [Fintype.sum_bool,Bool.not_true,Bool.not_false,atom_swap p u _ _ true false]
  module

/-! ## The unbalanced patterns integrate to zero -/

/-- The phase of a sign pattern on the collision coordinates. -/
def signPhase (ν : ℝ) (s : FourSigns) (k : FreeWaves) : ℝ :=
  ∑ l,waveSign (s l)*bareFrequency ν (0,collisionWaves k l)

theorem signPhase_cont (ν : ℝ) (s : FourSigns) : Continuous (signPhase ν s) := by
  have c : Continuous (fun k : SlabWave => bareFrequency ν (0,k)) :=
    (dispersion_cont ν).comp (continuous_const.prodMk continuous_id)
  unfold signPhase
  refine continuous_finset_sum _ fun l _ => continuous_const.mul (c.comp ?_)
  fin_cases l
  · exact continuous_fst
  · exact continuous_snd.fst
  · exact continuous_snd.snd
  · exact (continuous_fst.add continuous_snd.fst).sub continuous_snd.snd

theorem signPhase_flip (ν : ℝ) (s : FourSigns) (k : FreeWaves) :
    signPhase ν (fun l => !s l) k=-signPhase ν s k := by
  unfold signPhase
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  cases hs : s l <;> simp [hs,waveSign]

/-- **Unbalanced patterns have no resonance.** -/
theorem signPhase_ne (p : 0<ν) {s : FourSigns} (h : s ∉ twoPairs) (k : FreeWaves) : signPhase ν s k ≠ 0 := by
  have e := unbalanced_phase_ne p h (k.1,k.2.1,-k.2.2)
  have r (y : SlabWave) : bareFrequency ν (0,-y)=bareFrequency ν (0,y) := by
    rw [show ((0:ℝ),-y)=reverseWave (0,y) from rfl,reverse_frequency]
  have w : bareFrequency ν (0,lastWave (k.1,k.2.1,-k.2.2))=bareFrequency ν (0,k.1+k.2.1-k.2.2) := by
    rw [show lastWave (k.1,k.2.1,-k.2.2)=-(k.1+k.2.1-k.2.2) by simp [lastWave]; abel,r]
  rw [wavePhase,Fin.sum_univ_four] at e
  rw [signPhase]
  simp only [closedWaves,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,
    Matrix.head_cons,Matrix.tail_cons,r,w] at e
  rw [Fin.sum_univ_four]
  simpa [collisionWaves] using e

/-- The weight of the four-leg form of a basic operator. -/
def atomWeight (ν : ℝ) (rl rr : Bool) (h f : SlabWave → ℂ) (k : FreeWaves) : ℂ :=
  h (wrefl rl k.1)*f (wrefl rr k.2.1)/((bareFrequency ν (0,k.1):ℂ)*(bareFrequency ν (0,k.2.1):ℂ)*
    (bareFrequency ν (0,k.2.2):ℂ)^2*(bareFrequency ν (0,k.1+k.2.1-k.2.2):ℂ)^2)

theorem atomWeight_cont (p : 0<ν) (rl rr : Bool) {h f : SlabWave → ℂ} (hh : Continuous h) (hf : Continuous f) :
    Continuous (atomWeight ν rl rr h f) := by
  have c := omega_c ν
  have q (y : SlabWave) : (bareFrequency ν (0,y):ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (bare_frequency_pos p _).ne'
  unfold atomWeight
  refine Continuous.div ((hh.comp ((wrefl_cont rl).comp continuous_fst)).mul
    (hf.comp ((wrefl_cont rr).comp continuous_snd.fst)))
    ((((c.comp continuous_fst).mul (c.comp continuous_snd.fst)).mul ((c.comp continuous_snd.snd).pow 2)).mul
      ((c.comp ((continuous_fst.add continuous_snd.fst).sub continuous_snd.snd)).pow 2)) fun k => ?_
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (q _) (q _)) (pow_ne_zero 2 (q _))) (pow_ne_zero 2 (q _))

/-- **The form of a basic operator** is a phase `e^{iuΦ_s}` against a fixed weight. -/
theorem atom_form (p : 0<ν) (u : ℝ) (rl rr a b c d : Bool) {h f : SlabWave → ℂ}
    (hh : Continuous h) (hf : Continuous f) :
    ⟪(memLp_wave (Complex.continuous_conj.comp hh)).toLp _,
        (reflOp rl*atom p u a b c d*reflOp rr) ((memLp_wave hf).toLp _)⟫_ℂ=
      ∫ k,Complex.exp (((u*signPhase ν ![a,b,c,d] k:ℝ):ℂ)*Complex.I)*atomWeight ν rl rr h f k ∂freeLaw := by
  unfold atom
  rw [← pairOp_form _ _ _ _ _ _ hh hf]
  unfold fourLeg
  refine integral_congr_ae (Eventually.of_forall fun k => ?_)
  have q (y : SlabWave) : (bareFrequency ν (0,y):ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (bare_frequency_pos p _).ne'
  simp only [testedC_apply,freeC_apply,bareWeightedLeg,legPhase,atomWeight,
    signPhase,Fin.sum_univ_four,collisionWaves,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  simp only [wrefl,Bool.false_eq_true,if_false]
  push_cast
  simp only [mul_add,add_mul,Complex.exp_add]
  have q0 := q k.1; have q1 := q k.2.1; have q2 := q k.2.2; have q3 := q (k.1+k.2.1-k.2.2)
  field_simp

/-- A basic operator together with its total sign reversal. -/
def unbPair (p : 0<ν) (rl rr a b c d : Bool) (u : ℝ) : H →L[ℂ] H :=
  reflOp rl*(atom p u a b c d+atom p u (!a) (!b) (!c) (!d))*reflOp rr

theorem atom_norm (p : 0<ν) : ∃ C : ℝ,0<C ∧ ∀ u : ℝ,0≤u → ∀ a b c d,
    ‖atom p u a b c d‖ ≤ C*(1+u)^(-(7:ℝ)/3) := by
  obtain ⟨C,cp,hC⟩ := freeC_hat p
  refine ⟨ν⁻¹*ν⁻¹*C^2,by positivity,fun u hu a b c d => ?_⟩
  have wp := dispersion_weight_pos hu
  have q : 0 ≤ C/dispersionWeight u := by positivity
  have e := crossOpC_hat_norm (testedC p a false u) (testedC p b false u) (freeC p c false u)
    (freeC p d false u) q q (hC u hu _ _) (hC u hu _ _)
  have t1 := testedC_norm p a false u
  have t2 := testedC_norm p b false u
  have := decay_sq (C:=C) hu
  unfold atom
  calc _ ≤ _ := e
    _ ≤ ν⁻¹*(C/dispersionWeight u*(C/dispersionWeight u))*1*ν⁻¹ := by gcongr
    _ = _ := by rw [this]; ring

theorem unbPair_norm (p : 0<ν) : ∃ C : ℝ,0<C ∧ ∀ u : ℝ,0≤u → ∀ rl rr a b c d,
    ‖unbPair p rl rr a b c d u‖ ≤ C*(1+u)^(-(7:ℝ)/3) := by
  obtain ⟨C,cp,hC⟩ := atom_norm p
  refine ⟨2*C,by positivity,fun u hu rl rr a b c d => ?_⟩
  unfold unbPair
  have s := (norm_add_le _ _).trans (add_le_add (hC u hu a b c d) (hC u hu (!a) (!b) (!c) (!d)))
  calc _ ≤ 1*‖atom p u a b c d+atom p u (!a) (!b) (!c) (!d)‖*1 :=
        (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (reflOp_norm _) (norm_nonneg _))) (reflOp_norm _) (norm_nonneg _)
          (by positivity))
    _ ≤ _ := by rw [one_mul,mul_one]; linarith

theorem unbPair_continuous (p : 0<ν) (rl rr a b c d : Bool) : Continuous (unbPair p rl rr a b c d) := by
  unfold unbPair atom
  exact (continuous_const.mul ((crossOpC_continuous (testedC p _ _).continuous (testedC p _ _).continuous
    (freeC p _ _).continuous (freeC p _ _).continuous).add (crossOpC_continuous (testedC p _ _).continuous
    (testedC p _ _).continuous (freeC p _ _).continuous (freeC p _ _).continuous))).mul continuous_const

theorem decay_integrable (C : ℝ) : IntegrableOn (fun u : ℝ => C*(1+u)^(-(7:ℝ)/3)) (Ioi 0) := by
  have := integrableOn_add_rpow_Ioi_of_lt (a:=-(7:ℝ)/3) (c:=0) (m:=1) (by norm_num) (by norm_num)
  have e : (fun u : ℝ => C*(1+u)^(-(7:ℝ)/3))=fun u => C*(u+1)^(-(7:ℝ)/3) := by
    funext u; rw [add_comm]
  rw [e]; exact this.const_mul C

theorem unbPair_integrable (p : 0<ν) (rl rr a b c d : Bool) : IntegrableOn (unbPair p rl rr a b c d) (Ioi 0) := by
  obtain ⟨C,cp,hC⟩ := unbPair_norm p
  refine (decay_integrable C).mono' (unbPair_continuous p rl rr a b c d).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact hC u (le_of_lt hu) _ _ _ _ _ _

/-- The pair with its reversal carries `2cos(uΦ_s)`. -/
theorem unbPair_form (p : 0<ν) (u : ℝ) (rl rr a b c d : Bool) {h f : SlabWave → ℂ}
    (hh : Continuous h) (hf : Continuous f) :
    ⟪(memLp_wave (Complex.continuous_conj.comp hh)).toLp _,unbPair p rl rr a b c d u ((memLp_wave hf).toLp _)⟫_ℂ=
      ∫ k,(Real.cos (u*signPhase ν ![a,b,c,d] k):ℂ)*(2*atomWeight ν rl rr h f k) ∂freeLaw := by
  have W := atomWeight_cont p rl rr hh hf
  have int (s : FourSigns) : Integrable (fun k => Complex.exp (((u*signPhase ν s k:ℝ):ℂ)*Complex.I)*
      atomWeight ν rl rr h f k) freeLaw :=
    ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.mul
      (signPhase_cont ν s))).mul continuous_const)).mul W).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold unbPair
  rw [mul_add,add_mul,ContinuousLinearMap.add_apply,inner_add_right,atom_form p u rl rr a b c d hh hf,
    atom_form p u rl rr (!a) (!b) (!c) (!d) hh hf,← integral_add (int _) (int _)]
  refine integral_congr_ae (Eventually.of_forall fun k => ?_)
  have e : (![!a,!b,!c,!d] : FourSigns)=fun l => !(![a,b,c,d] : FourSigns) l := by
    funext l; fin_cases l <;> rfl
  simp only
  rw [e,signPhase_flip]
  set x := signPhase ν ![a,b,c,d] k
  rw [show ((u*-x:ℝ):ℂ)*Complex.I=(-(u*x:ℝ):ℂ)*Complex.I by push_cast; ring,Complex.exp_mul_I,
    Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg,Complex.ofReal_cos]
  ring

/-- **Without resonance the time integral vanishes.** Damping by `e^{-ηu}`
turns `cos(uΦ)` into `η/(η²+Φ²)`, which tends to zero uniformly since
`|Φ|` is bounded below. -/
theorem unbPair_inner_integral (p : 0<ν) {rl rr a b c d : Bool} (hs : ![a,b,c,d] ∉ twoPairs)
    {h f : SlabWave → ℂ} (hh : Continuous h) (hf : Continuous f) :
    ∫ u in Ioi (0:ℝ),⟪(memLp_wave (Complex.continuous_conj.comp hh)).toLp _,
      unbPair p rl rr a b c d u ((memLp_wave hf).toLp _)⟫_ℂ=0 := by
  set G := (memLp_wave (Complex.continuous_conj.comp hh)).toLp _
  set F := (memLp_wave hf).toLp f
  set φ := signPhase ν ![a,b,c,d]
  set A : FreeWaves → ℂ := fun k => 2*atomWeight ν rl rr h f k
  have φc : Continuous φ := signPhase_cont ν _
  have Ac : Continuous A := continuous_const.mul (atomWeight_cont p rl rr hh hf)
  have Ai : Integrable A freeLaw := Ac.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨k₀,-,hk⟩ := isCompact_univ.exists_isMinOn univ_nonempty (continuous_abs.comp φc).continuousOn
  set m := |φ k₀|
  have mp : 0<m := abs_pos.2 (signPhase_ne p hs k₀)
  have hm (k : FreeWaves) : m ≤ |φ k| := hk (mem_univ k)
  obtain ⟨C,cp,hC⟩ := unbPair_norm p
  set T : ℝ → ℂ := fun u => ⟪G,unbPair p rl rr a b c d u F⟫_ℂ
  have Tc : Continuous T :=
    continuous_const.inner ((unbPair_continuous p _ _ _ _ _ _).clm_apply continuous_const)
  have g : IntegrableOn (fun u : ℝ => C*(1+u)^(-(7:ℝ)/3)*(‖G‖*‖F‖)) (Ioi 0) :=
    (decay_integrable C).mul_const _
  have L2 : Tendsto (fun η => ∫ u in Ioi (0:ℝ),(Real.exp (-η*u):ℂ)*T u) (𝓝[>] 0)
      (𝓝 (∫ u in Ioi (0:ℝ),T u)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ g ?_
    · exact Eventually.of_forall fun η => ((Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul Tc).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with η hη
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      have e1 : Real.exp (-η*u) ≤ 1 := Real.exp_le_one_iff.2 (by
        have : (0:ℝ)<η := hη; have : (0:ℝ)<u := hu; nlinarith)
      have e2 : ‖T u‖ ≤ C*(1+u)^(-(7:ℝ)/3)*(‖G‖*‖F‖) := by
        refine (norm_inner_le_norm _ _).trans ?_
        have := (unbPair p rl rr a b c d u).le_opNorm F
        have hb := hC u (le_of_lt hu) rl rr a b c d
        calc ‖G‖*‖unbPair p rl rr a b c d u F‖ ≤ ‖G‖*(C*(1+u)^(-(7:ℝ)/3)*‖F‖) :=
              mul_le_mul_of_nonneg_left (this.trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _)))
                (norm_nonneg _)
          _ = _ := by ring
      calc Real.exp (-η*u)*‖T u‖ ≤ 1*‖T u‖ := mul_le_mul_of_nonneg_right e1 (norm_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact e2
    · refine Eventually.of_forall fun u => ?_
      have : Tendsto (fun η : ℝ => (Real.exp (-η*u):ℂ)*T u) (𝓝 0) (𝓝 ((Real.exp (-0*u):ℂ)*T u)) :=
        ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
          (continuous_id.neg.mul continuous_const))).mul continuous_const).tendsto 0
      simp only [neg_zero,zero_mul,Real.exp_zero,Complex.ofReal_one,one_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
  have ev : (fun η => ∫ u in Ioi (0:ℝ),(Real.exp (-η*u):ℂ)*T u) =ᶠ[𝓝[>] 0]
      fun η => ∫ k,(resonanceKernel η (φ k):ℂ)*A k ∂freeLaw := by
    filter_upwards [self_mem_nhdsWithin] with η hη
    have Tf (u : ℝ) : T u=∫ k,(Real.cos (u*φ k):ℂ)*A k ∂freeLaw := unbPair_form p u rl rr a b c d hh hf
    simp only [Tf]
    exact damped_average_eq Ai φc hη
  have L3 : Tendsto (fun η => ∫ k,(resonanceKernel η (φ k):ℂ)*A k ∂freeLaw) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a:=fun η => η/m^2*∫ k,‖A k‖ ∂freeLaw) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with η hη
      have hη : (0:ℝ)<η := hη
      rw [← integral_const_mul]
      refine norm_integral_le_of_norm_le (Ai.norm.const_mul _) (Eventually.of_forall fun k => ?_)
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,resonanceKernel,abs_of_pos (by
        have := sq_nonneg (φ k); positivity)]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have h1 : m^2 ≤ η^2+φ k^2 := by
        have : m^2 ≤ φ k^2 := by rw [← sq_abs (φ k)]; exact pow_le_pow_left₀ mp.le (hm k) 2
        nlinarith [sq_nonneg η]
      exact div_le_div_of_nonneg_left hη.le (by positivity) h1
    · have : Tendsto (fun η : ℝ => η/m^2*∫ k,‖A k‖ ∂freeLaw) (𝓝 0) (𝓝 (0/m^2*∫ k,‖A k‖ ∂freeLaw)) :=
        ((continuous_id.div_const _).mul continuous_const).tendsto 0
      rw [zero_div,zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique L2 (L3.congr' ev.symm)

/-- An operator whose forms vanish on continuous functions is zero. -/
theorem op_zero_of_forms (T : H →L[ℂ] H) (hT : ∀ {h f : SlabWave → ℂ} (hh : Continuous h) (hf : Continuous f),
    ⟪(memLp_wave (Complex.continuous_conj.comp hh)).toLp _,T ((memLp_wave hf).toLp _)⟫_ℂ=0) : T=0 := by
  apply ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.2 waveBasis.dense_span)
  rintro _ ⟨i,rfl⟩
  apply waveBasis.repr.injective
  ext j
  rw [waveBasis.repr_apply_apply,waveBasis.repr_apply_apply]
  have hh : Continuous (fun k => conj (stepWave j k)) := Complex.continuous_conj.comp (stepWave_cont j)
  have eG : waveBasis j=(memLp_wave (Complex.continuous_conj.comp hh)).toLp _ := by
    rw [coe_waveBasis]
    apply Lp.ext
    filter_upwards [stepLp_ae j,(memLp_wave (Complex.continuous_conj.comp hh)).coeFn_toLp] with k e1 e2
    rw [e1,e2]; simp
  have eF : waveBasis i=(memLp_wave (stepWave_cont i)).toLp _ := by
    rw [coe_waveBasis]
    apply Lp.ext
    filter_upwards [stepLp_ae i,(memLp_wave (stepWave_cont i)).coeFn_toLp] with k e1 e2
    rw [e1,e2]
  rw [eG,eF,hT hh (stepWave_cont i)]
  simp

theorem unbPair_integral (p : 0<ν) {rl rr a b c d : Bool} (hs : ![a,b,c,d] ∉ twoPairs) :
    ∫ u in Ioi (0:ℝ),unbPair p rl rr a b c d u=0 := by
  apply op_zero_of_forms
  intro h f hh hf
  rw [ContinuousLinearMap.integral_apply (unbPair_integrable p rl rr a b c d),
    ← integral_inner ((unbPair_integrable p rl rr a b c d).apply_continuousLinearMap _)]
  exact unbPair_inner_integral p hs hh hf

/-- Families integrable on `(0,∞)` with zero integral. -/
def NullFamily (Y : ℝ → H →L[ℂ] H) : Prop :=
  Integrable Y ((volume : Measure ℝ).restrict (Ioi 0)) ∧ ∫ u in Ioi (0:ℝ),Y u=0

theorem NullFamily.add {Y Z : ℝ → H →L[ℂ] H} (a : NullFamily Y) (b : NullFamily Z) :
    NullFamily (fun u => Y u+Z u) :=
  by refine ⟨?_,?_⟩
     · exact Integrable.add (ε':=H →L[ℂ] H) a.1 b.1
     · simp only; rw [integral_add a.1 b.1,a.2,b.2,add_zero]

theorem NullFamily.sub {Y Z : ℝ → H →L[ℂ] H} (a : NullFamily Y) (b : NullFamily Z) :
    NullFamily (fun u => Y u-Z u) :=
  by refine ⟨?_,?_⟩
     · exact Integrable.sub (β:=H →L[ℂ] H) a.1 b.1
     · simp only; rw [integral_sub a.1 b.1,a.2,b.2,sub_zero]

theorem NullFamily.smul {Y : ℝ → H →L[ℂ] H} (c : ℂ) (a : NullFamily Y) : NullFamily (fun u => c•Y u) :=
  by refine ⟨?_,?_⟩
     · exact a.1.smul c
     · rw [integral_smul,a.2,smul_zero]

theorem unbPair_null (p : 0<ν) {rl rr a b c d : Bool} (hs : ![a,b,c,d] ∉ twoPairs) :
    NullFamily (unbPair p rl rr a b c d) :=
  ⟨unbPair_integrable p rl rr a b c d,unbPair_integral p hs⟩

theorem NullFamily.sum {Y : Fin 10 → ℝ → H →L[ℂ] H} (h : ∀ j,NullFamily (Y j)) :
    NullFamily (fun u => ∑ j,Y j u) :=
  by refine ⟨?_,?_⟩
     · exact integrable_finset_sum (ε':=H →L[ℂ] H) Finset.univ fun j _ => (h j).1
     · rw [integral_finset_sum Finset.univ fun j _ => (h j).1]
       exact Finset.sum_eq_zero fun j _ => (h j).2

/-- The ten unbalanced patterns `(coefficient,rl,rr,a,b,c,d)` at `σ=true`. -/
def remPat : Fin 10 → ℂ × Bool × Bool × Bool × Bool × Bool × Bool :=
  ![(1,false,true,false,true,true,true),(1,false,true,false,true,false,false),
    (-1,false,false,false,false,false,false),(-1,false,false,false,false,true,false),
    (-1,false,false,false,false,false,true),(-1,true,true,true,true,true,true),
    (-1,true,true,true,true,true,false),(-1,true,true,true,true,false,true),
    (1,true,false,true,false,true,true),(1,true,false,true,false,false,false)]

def remTerm (p : 0<ν) (j : Fin 10) (u : ℝ) : H →L[ℂ] H :=
  (remPat j).1•unbPair p (remPat j).2.1 (remPat j).2.2.1 (remPat j).2.2.2.1 (remPat j).2.2.2.2.1
    (remPat j).2.2.2.2.2.1 (remPat j).2.2.2.2.2.2 u

theorem remPat_unbalanced (j : Fin 10) :
    ![(remPat j).2.2.2.1,(remPat j).2.2.2.2.1,(remPat j).2.2.2.2.2.1,(remPat j).2.2.2.2.2.2] ∉ twoPairs := by
  fin_cases j <;> decide

theorem remTerm_null (p : 0<ν) (j : Fin 10) : NullFamily (remTerm p j) := by
  unfold remTerm; exact (unbPair_null p (remPat_unbalanced j)).smul _

theorem zeroRem_eq (p : 0<ν) (u : ℝ) : zeroRem p u=(-(9/16):ℂ)•∑ j,remTerm p j u := by
  unfold zeroRem remTerm unbPair reflOp
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,remPat,Fintype.sum_bool,Bool.not_true,Bool.not_false,
    Matrix.cons_val_zero,Matrix.cons_val_succ,if_true,Bool.false_eq_true,if_false,mul_add,add_mul,
    one_mul,mul_one,add_zero]
  module

/-- **The unbalanced remainder integrates to zero.** -/
theorem zeroRem_null (p : 0<ν) : NullFamily (zeroRem p) := by
  rw [show zeroRem p=fun u => (-(9/16):ℂ)•∑ j,remTerm p j u from funext (zeroRem_eq p)]
  exact (NullFamily.sum (remTerm_null p)).smul _

theorem zeroCross_integrable (p : 0<ν) : IntegrableOn (zeroCross p) (Ioi 0) := by
  have e : zeroCross p=fun u => (9/16:ℂ)•crossTimeOp p u+zeroRem p u := funext (zero_cross_split p)
  rw [e]
  exact Integrable.add (ε':=H →L[ℂ] H) ((crossTimeOp_integrable p).smul (9/16:ℂ)) (zeroRem_null p).1

/-- **At total momentum zero the time-integrated cross part is the compact
part of the collision operator.** -/
theorem zeroCross_integral (p : 0<ν) : ∫ u in Ioi (0:ℝ),zeroCross p u=(9/16:ℂ)•crossIntOp p := by
  simp_rw [zero_cross_split p]
  rw [integral_add (show Integrable (fun u => (9/16:ℂ)•crossTimeOp p u) ((volume : Measure ℝ).restrict (Ioi 0))
    from (crossTimeOp_integrable p).smul (9/16:ℂ)) (zeroRem_null p).1,integral_smul,(zeroRem_null p).2,add_zero]
  rfl

/-! ## The multiplication part -/

/-- The multiplier `6h_t cos(tΩ)` of the return at total momentum zero. -/
def oscC (p : 0<ν) : C(ℝ,C(SlabWave,ℂ)) :=
  ContinuousMap.curry ⟨fun q : ℝ × SlabWave => 6*EulerSum.oscillation208 ν q.1 q.2,
    continuous_const.mul (EulerSum.oscillation_cont208 p)⟩

theorem oscC_apply (p : 0<ν) (t : ℝ) (k : SlabWave) : oscC p t k=6*EulerSum.oscillation208 ν t k := rfl

/-- The multiplication part of the return at total momentum zero. -/
def zeroMul (p : 0<ν) (t : ℝ) : H →L[ℂ] H := waveMul (oscC p t).continuous

theorem zeroMul_continuous (p : 0<ν) : Continuous (zeroMul p) := by
  rw [continuous_iff_continuousAt]
  intro u0
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g:=fun u => ‖oscC p u-oscC p u0‖) (fun _ => norm_nonneg _) (fun u => ?_) ?_
  · unfold zeroMul
    rw [waveMul_sub]
    exact waveMul_norm_le _ (norm_nonneg _) fun x => cmap_le (oscC p u-oscC p u0) x
  · have := ((oscC p).continuous.sub (continuous_const (y:=oscC p u0))).norm.tendsto u0
    simpa using this

theorem zeroMul_integrable (p : 0<ν) : IntegrableOn (zeroMul p) (Ioi 0) := by
  obtain ⟨b,bi,hb⟩ := EulerSum.majorant208 p (ν:=ν)
  refine (bi.const_mul 6).mono' (zeroMul_continuous p).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  refine waveMul_norm_le _ (by have := (norm_nonneg _).trans (hb t ht 0).2; positivity) fun k => ?_
  rw [oscC_apply,norm_mul]
  norm_num
  exact (hb t ht k).2

theorem inner_cont_form {h : SlabWave → ℂ} (hh : Continuous h) (X : H) :
    ⟪(memLp_wave (Complex.continuous_conj.comp hh)).toLp _,X⟫_ℂ=∫ k,h k*X k ∂waveLaw := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(memLp_wave (Complex.continuous_conj.comp hh)).coeFn_toLp] with k e
  rw [RCLike.inner_apply,e]; simp [mul_comm]

theorem waveMul_form {g h f : SlabWave → ℂ} (hg : Continuous g) (hh : Continuous h) (hf : Continuous f) :
    ⟪(memLp_wave (Complex.continuous_conj.comp hh)).toLp _,waveMul hg ((memLp_wave hf).toLp _)⟫_ℂ=
      ∫ k,h k*(g k*f k) ∂waveLaw := by
  rw [inner_cont_form hh]
  apply integral_congr_ae
  filter_upwards [waveMul_ae hg ((memLp_wave hf).toLp _),(memLp_wave hf).coeFn_toLp] with k e1 e2
  rw [e1,e2]

/-- **The multiplication part integrates to `2λ`** (Lemma le:lambda). -/
theorem zeroMul_integral (p : 0<ν) : ∫ t in Ioi (0:ℝ),zeroMul p t=lossMul p := by
  rw [← sub_eq_zero]
  apply op_zero_of_forms
  intro h f hh hf
  rw [ContinuousLinearMap.sub_apply,inner_sub_right,sub_eq_zero,
    ContinuousLinearMap.integral_apply (zeroMul_integrable p),
    ← integral_inner ((zeroMul_integrable p).apply_continuousLinearMap _)]
  simp only [zeroMul,waveMul_form _ hh hf]
  rw [lossMul,waveMul_form _ hh hf]
  obtain ⟨Mh,hMh⟩ := isCompact_univ.exists_bound_of_continuousOn hh.continuousOn
  obtain ⟨Mf,hMf⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨b,bi,hb⟩ := EulerSum.majorant208 p (ν:=ν)
  have jc : Continuous (fun x : ℝ × SlabWave => h x.2*(oscC p x.1 x.2*f x.2)) :=
    (hh.comp continuous_snd).mul (((continuous_const.mul (EulerSum.oscillation_cont208 p))).mul
      (hf.comp continuous_snd))
  have I : Integrable (Function.uncurry fun t k => h k*(oscC p t k*f k))
      ((volume.restrict (Ioi (0:ℝ))).prod waveLaw) := by
    refine ((bi.const_mul (Mh*(6*Mf))).comp_fst waveLaw).mono' jc.aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)] with x hx
    simp only [Function.uncurry,oscC_apply,norm_mul]
    have a := hMh x.2 (mem_univ _); have c := hMf x.2 (mem_univ _); have d := (hb x.1 hx x.2).2
    have : ‖(6:ℂ)‖=6 := by norm_num
    rw [this]
    have e0 : 0 ≤ Mh := (norm_nonneg _).trans a
    have e1 : 0 ≤ b x.1 := (norm_nonneg _).trans d
    calc ‖h x.2‖*(6*‖EulerSum.oscillation208 ν x.1 x.2‖*‖f x.2‖) ≤ Mh*(6*b x.1*Mf) := by gcongr
      _ = _ := by ring
  rw [integral_integral_swap I]
  refine integral_congr_ae (Eventually.of_forall fun k => ?_)
  have l := EulerSum.loss_time208 p k true
  simp only [oscC_apply]
  rw [show (fun t => h k*(6*EulerSum.oscillation208 ν t k*f k))=fun t => (6*h k*f k)*EulerSum.oscillation208 ν t k by
    funext t; ring,integral_const_mul]
  change _=h k*(2*(EulerSum.loss208 ν k:ℂ)*f k)
  rw [EulerSum.loss208,l]
  ring

/-! ## The return at total momentum zero -/

/-- **The continuum return at total momentum zero** at time `t`: the
multiplication `6h_t cos(tΩ)` and the cross part. -/
def zeroReturn (p : 0<ν) (t : ℝ) : H →L[ℂ] H := zeroMul p t+zeroCross p t

theorem zeroReturn_integrable (p : 0<ν) : IntegrableOn (zeroReturn p) (Ioi 0) :=
  Integrable.add (ε':=H →L[ℂ] H) (zeroMul_integrable p) (zeroCross_integrable p)

/-- **The integrated return at total momentum zero is `𝒜`.** -/
theorem zeroReturn_integral (p : 0<ν) : ∫ t in Ioi (0:ℝ),zeroReturn p t=bareCollisionOperator ν p := by
  unfold zeroReturn
  rw [integral_add (zeroMul_integrable p) (zeroCross_integrable p),zeroMul_integral,zeroCross_integral,
    collision_decomp]

/-- **Paper (proof of Lemma le:return-positive):** "At `p=0` the full
compression integrated up to `H` tends in norm, as `H→∞`, to `𝒜`." This is
the continuum side; the grid compression is compared with it separately. -/
theorem zeroReturn_tendsto (p : 0<ν) :
    Tendsto (fun T : ℝ => ∫ t in (0:ℝ)..T,zeroReturn p t) atTop (𝓝 (bareCollisionOperator ν p)) := by
  rw [← zeroReturn_integral p]
  exact intervalIntegral_tendsto_integral_Ioi 0 (zeroReturn_integrable p) tendsto_id
