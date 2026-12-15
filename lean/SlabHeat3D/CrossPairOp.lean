import SlabHeat3D.CrossOpCont
import SlabHeat3D.CrossTimeForm
import SlabHeat3D.IntegralSubmodule

/-! # The fixed-time operator of each cross pair

Paper (proof of Proposition pr:gap): "Up to bounded multipliers and
reflections its operator norm is bounded by the product of two Fourier
suprema." Each cross pair `(i,j)` at time `u` and sign `σ` is the form of
`R^{[i≥2]} α M_{φ̂ψ̂} R β R^{[j≥2]}`, continuous in `u`.
-/

namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
open scoped ComplexConjugate InnerProductSpace
local notation "H" => Lp ℂ 2 waveLaw

/-- Reflection or identity. -/
def wrefl (r : Bool) (y : SlabWave) : SlabWave := if r then -y else y

theorem wrefl_cont (r : Bool) : Continuous (wrefl r) := by
  cases r
  · exact continuous_id
  · exact continuous_neg

/-- `R` or the identity on `L²`. -/
def reflOp (r : Bool) : H →L[ℂ] H := if r then waveReflect else 1

theorem toLp_wrefl {f : SlabWave → ℂ} (hf : Continuous f) (r : Bool) :
    (memLp_wave (hf.comp (wrefl_cont r))).toLp _=reflOp r ((memLp_wave hf).toLp f) := by
  cases r
  · simp only [reflOp,Bool.false_eq_true,if_false,ContinuousLinearMap.one_apply]
    rfl
  · simp only [reflOp,if_true]
    apply Lp.ext
    have h := Lp.coeFn_compMeasurePreserving ((memLp_wave hf).toLp f) wave_neg_preserving
    filter_upwards [(memLp_wave (hf.comp (wrefl_cont true))).coeFn_toLp,h,
      wave_neg_preserving.quasiMeasurePreserving.ae ((memLp_wave hf).coeFn_toLp)] with x e1 e2 e3
    change _=(Lp.compMeasurePreserving _ wave_neg_preserving ((memLp_wave hf).toLp f) : SlabWave → ℂ) x
    rw [e1,e2]; simp only [Function.comp_apply] at e3 ⊢; rw [e3]; rfl

theorem reflOp_inner (r : Bool) (a b : H) : ⟪reflOp r a,b⟫_ℂ=⟪a,reflOp r b⟫_ℂ := by
  cases r
  · simp [reflOp]
  · simp only [reflOp,if_true]
    have inv : waveReflect (waveReflect b)=b := by
      apply Lp.ext
      have h1 := Lp.coeFn_compMeasurePreserving (waveReflect b) wave_neg_preserving
      have h2 := Lp.coeFn_compMeasurePreserving b wave_neg_preserving
      filter_upwards [h1,wave_neg_preserving.quasiMeasurePreserving.ae h2] with x e1 e2
      change (Lp.compMeasurePreserving _ wave_neg_preserving (waveReflect b) : SlabWave → ℂ) x=_
      rw [e1]; simp only [Function.comp_apply] at e2 ⊢
      change (Lp.compMeasurePreserving _ wave_neg_preserving b : SlabWave → ℂ) (-x)=_
      rw [e2,neg_neg]
    have iso (a b : H) : ⟪waveReflect a,waveReflect b⟫_ℂ=⟪a,b⟫_ℂ :=
      (Lp.compMeasurePreservingₗᵢ ℂ (fun x : SlabWave => -x) wave_neg_preserving).inner_map_map a b
    conv_lhs => rw [← inv]
    rw [iso]

/-- The general fixed-time pair form. -/
theorem pairOp_form (rh rf : Bool) (α β φ ψ : C(SlabWave,ℂ)) {h f : SlabWave → ℂ}
    (hh : Continuous h) (hf : Continuous f) :
    fourLeg (fun y => α y*h (wrefl rh y)) (fun y => β y*f (wrefl rf y)) φ ψ=
      ⟪(memLp_wave (Complex.continuous_conj.comp hh)).toLp _,
        (reflOp rh*crossOpC α β φ ψ*reflOp rf) ((memLp_wave hf).toLp _)⟫_ℂ := by
  have e := crossOp_form α.continuous β.continuous φ.continuous ψ.continuous
    (hh.comp (wrefl_cont rh)) (hf.comp (wrefl_cont rf))
  unfold fourLeg
  refine e.trans ?_
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,← reflOp_inner,← toLp_wrefl hf rf]
  congr 1
  rw [← toLp_wrefl (Complex.continuous_conj.comp hh) rh]
  rfl

variable {ν : ℝ}

theorem omega_c (ν : ℝ) : Continuous (fun y : SlabWave => (bareFrequency ν (0,y):ℂ)) :=
  Complex.continuous_ofReal.comp ((dispersion_cont ν).comp (continuous_const.prodMk continuous_id))

/-- The tested leg `e^{±iuΩ}/Ω`, possibly reflected, as a continuous family. -/
def testedC (p : 0<ν) (s r : Bool) : C(ℝ,C(SlabWave,ℂ)) :=
  ContinuousMap.curry ⟨fun q : ℝ × SlabWave => legPhase ν q.1 s (wrefl r q.2)/
    (bareFrequency ν (0,wrefl r q.2):ℂ),by
    have c := omega_c ν
    have w := wrefl_cont r
    refine Continuous.div ?_ (c.comp (w.comp continuous_snd))
      fun q => Complex.ofReal_ne_zero.2 (bare_frequency_pos p _).ne'
    unfold legPhase
    have d := dispersion_cont ν
    fun_prop⟩

/-- The untested leg `e^{±iuΩ}/Ω²`, possibly reflected. -/
def freeC (p : 0<ν) (s r : Bool) : C(ℝ,C(SlabWave,ℂ)) :=
  ContinuousMap.curry ⟨fun q : ℝ × SlabWave => bareWeightedLeg ν q.1 s (wrefl r q.2),by
    have c := omega_c ν
    have w := wrefl_cont r
    unfold bareWeightedLeg
    refine Continuous.mul ?_ (((c.comp (w.comp continuous_snd)).pow 2).inv₀
      fun q => pow_ne_zero 2 (Complex.ofReal_ne_zero.2 (bare_frequency_pos p _).ne'))
    unfold legPhase
    have d := dispersion_cont ν
    fun_prop⟩

/-- The two untested legs. -/
def otherLo (i j : Fin 4) : Fin 4 := if i ≠ 0 ∧ j ≠ 0 then 0 else if i ≠ 1 ∧ j ≠ 1 then 1 else 2
def otherHi (i j : Fin 4) : Fin 4 := if i ≠ 3 ∧ j ≠ 3 then 3 else if i ≠ 2 ∧ j ≠ 2 then 2 else 1

/-- **The fixed-time operator of the pair `(i,j)` and sign `σ`.** -/
def pairOpU (p : 0<ν) (u : ℝ) (σ : Bool) (i j : Fin 4) : H →L[ℂ] H :=
  reflOp (decide (2 ≤ i))*crossOpC (testedC p (sg σ i) (decide (2 ≤ i)) u)
    (testedC p (sg σ j) (decide (2 ≤ j)) u) (freeC p (sg σ (otherLo i j)) (decide (otherLo i j<2)) u)
    (freeC p (sg σ (otherHi i j)) (decide (otherHi i j<2)) u)*reflOp (decide (2 ≤ j))

local macro "pair_fin" : tactic => `(tactic| (congr 1 <;> funext y <;>
  simp [pairLegs,testedC,freeC,wrefl,bareWeightedLeg,otherLo,otherHi,div_eq_mul_inv] <;> ring))

set_option maxHeartbeats 4000000 in
/-- **The pair term is the form of `pairOpU`.** -/
theorem pairOpU_form (p : 0<ν) (u : ℝ) (σ : Bool) {i j : Fin 4} (hij : i ≠ j) {h f : SlabWave → ℂ}
    (hh : Continuous h) (hf : Continuous f) :
    ∫ k,∏ l,pairLegs ν u σ i j h f l (collisionWaves k l) ∂freeLaw=
      ⟪(memLp_wave (Complex.continuous_conj.comp hh)).toLp _,pairOpU p u σ i j ((memLp_wave hf).toLp _)⟫_ℂ := by
  rw [pair_fourLeg]
  have c := pairLegs_cont p u σ i j hh hf
  have n (l : Fin 4) : Continuous (fun y => pairLegs ν u σ i j h f l (-y)) := (c l).comp continuous_neg
  unfold pairOpU
  rw [← pairOp_form _ _ _ _ _ _ hh hf]
  fin_cases i <;> fin_cases j <;> simp at hij
  · pair_fin
  · rw [fourLeg_refl (c 0) (c 1) (c 2) (c 3)]
    pair_fin
  · rw [fourLeg_swap23 (c 0) (c 1) (c 2) (c 3),fourLeg_refl (c 0) (c 1) (c 3) (c 2)]
    pair_fin
  · rw [fourLeg_swap01 (c 0) (c 1) (c 2) (c 3)]
    pair_fin
  · rw [fourLeg_swap01 (c 0) (c 1) (c 2) (c 3),fourLeg_refl (c 1) (c 0) (c 2) (c 3)]
    pair_fin
  · rw [fourLeg_swap01 (c 0) (c 1) (c 2) (c 3),fourLeg_swap23 (c 1) (c 0) (c 2) (c 3),
      fourLeg_refl (c 1) (c 0) (c 3) (c 2)]
    pair_fin
  · rw [fourLeg_refl (c 0) (c 1) (c 2) (c 3),fourLeg_swap01 (c 0) (n 2) (n 1) (c 3)]
    pair_fin
  · rw [fourLeg_swap01 (c 0) (c 1) (c 2) (c 3),fourLeg_refl (c 1) (c 0) (c 2) (c 3),
      fourLeg_swap01 (c 1) (n 2) (n 0) (c 3)]
    pair_fin
  · rw [fourLeg_refl (c 0) (c 1) (c 2) (c 3),fourLeg_swap01 (c 0) (n 2) (n 1) (c 3),
      fourLeg_swap23 (n 2) (c 0) (n 1) (c 3),fourLeg_refl (n 2) (c 0) (c 3) (n 1)]
    pair_fin
  · rw [fourLeg_swap23 (c 0) (c 1) (c 2) (c 3),fourLeg_refl (c 0) (c 1) (c 3) (c 2),
      fourLeg_swap01 (c 0) (n 3) (n 1) (c 2)]
    pair_fin
  · rw [fourLeg_swap01 (c 0) (c 1) (c 2) (c 3),fourLeg_swap23 (c 1) (c 0) (c 2) (c 3),
      fourLeg_refl (c 1) (c 0) (c 3) (c 2),fourLeg_swap01 (c 1) (n 3) (n 0) (c 2)]
    pair_fin
  · rw [fourLeg_refl (c 0) (c 1) (c 2) (c 3),fourLeg_swap01 (c 0) (n 2) (n 1) (c 3),
      fourLeg_swap23 (n 2) (c 0) (n 1) (c 3),fourLeg_refl (n 2) (c 0) (c 3) (n 1),
      fourLeg_swap01 (n 2) (n 3) (n 0) (n 1)]
    pair_fin

theorem testedC_apply (p : 0<ν) (s r : Bool) (u : ℝ) (y : SlabWave) :
    testedC p s r u y=legPhase ν u s (wrefl r y)/(bareFrequency ν (0,wrefl r y):ℂ) := rfl

theorem freeC_apply (p : 0<ν) (s r : Bool) (u : ℝ) (y : SlabWave) :
    freeC p s r u y=bareWeightedLeg ν u s (wrefl r y) := rfl

theorem testedC_norm (p : 0<ν) (s r : Bool) (u : ℝ) : ‖testedC p s r u‖ ≤ ν⁻¹ := by
  refine (ContinuousMap.norm_le _ (inv_nonneg.2 p.le)).2 fun y => ?_
  rw [testedC_apply,norm_div,leg_phase_unit,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (bare_frequency_pos p _),one_div]
  exact (inv_le_inv₀ (bare_frequency_pos p _) p).2 (frequency_ge p _)

theorem freeC_hat (p : 0<ν) : ∃ C : ℝ,0<C ∧ ∀ u : ℝ,0≤u → ∀ s r n,
    ‖waveHat (freeC p s r u) n‖ ≤ C/dispersionWeight u := by
  obtain ⟨C,cp,hC⟩ := bare_weighted_decay p
  refine ⟨C,cp,fun u hu s r n => ?_⟩
  have wp := dispersion_weight_pos hu
  have b (m : RelativeStep) : ‖waveHat (bareWeightedLeg ν u s) m‖ ≤ C/dispersionWeight u := by
    rw [le_div_iff₀ wp,mul_comm]; exact hC u hu s m
  have e : (⇑(freeC p s r u))=fun y => bareWeightedLeg ν u s (wrefl r y) := rfl
  rw [e]
  cases r
  · exact b n
  · simp only [wrefl,if_true]; rw [waveHat_neg]; exact b _

theorem reflOp_norm (r : Bool) : ‖reflOp r‖ ≤ 1 := by
  cases r
  · simp only [reflOp,Bool.false_eq_true,if_false]; exact ContinuousLinearMap.norm_id_le
  · exact waveReflect_norm

theorem crossOpC_hat_norm (α β φ ψ : C(SlabWave,ℂ)) {S T : ℝ} (hS : 0 ≤ S) (hT : 0 ≤ T)
    (bφ : ∀ n,‖waveHat φ n‖ ≤ S) (bψ : ∀ n,‖waveHat ψ n‖ ≤ T) :
    ‖crossOpC α β φ ψ‖ ≤ ‖α‖*(S*T)*1*‖β‖ := by
  rw [crossOpC_eq]
  refine norm_mul4_le (waveMul_norm_le _ (norm_nonneg _) (cmap_le α)) ?_ waveReflect_norm
    (waveMul_norm_le _ (norm_nonneg _) (cmap_le β))
  refine waveMult_norm_le _ (by positivity) fun n => ?_
  rw [conv_repr φ.continuous ψ.continuous,norm_mul]
  exact mul_le_mul (bφ n) (bψ n) (norm_nonneg _) hS

/-- **The pair operator is compact.** -/
theorem pairOpU_compact (p : 0<ν) (u : ℝ) (σ : Bool) (i j : Fin 4) : IsCompactOperator (pairOpU p u σ i j) := by
  unfold pairOpU crossOpC
  rw [ContinuousLinearMap.mul_def,ContinuousLinearMap.mul_def,ContinuousLinearMap.coe_comp',
    ContinuousLinearMap.coe_comp']
  exact ((crossOp_compact _ _ _ _).clm_comp _).comp_clm _

/-- **The pair operator decays like `(1+u)^{-7/3}`.** -/
theorem pairOpU_norm (p : 0<ν) : ∃ C : ℝ,0<C ∧ ∀ u : ℝ,0≤u → ∀ σ i j,
    ‖pairOpU p u σ i j‖ ≤ C*(1+u)^(-(7:ℝ)/3) := by
  obtain ⟨C,cp,hC⟩ := freeC_hat p
  refine ⟨ν⁻¹*ν⁻¹*C^2,by positivity,fun u hu σ i j => ?_⟩
  have wp := dispersion_weight_pos hu
  have q : 0 ≤ C/dispersionWeight u := by positivity
  have a := crossOpC_hat_norm (testedC p (sg σ i) (decide (2 ≤ i)) u) (testedC p (sg σ j) (decide (2 ≤ j)) u)
    (freeC p (sg σ (otherLo i j)) (decide (otherLo i j<2)) u)
    (freeC p (sg σ (otherHi i j)) (decide (otherHi i j<2)) u) q q (hC u hu _ _) (hC u hu _ _)
  unfold pairOpU
  have t1 := testedC_norm p (sg σ i) (decide (2 ≤ i)) u
  have t2 := testedC_norm p (sg σ j) (decide (2 ≤ j)) u
  have := decay_sq (C:=C) hu
  have a' : ‖crossOpC (testedC p (sg σ i) (decide (2 ≤ i)) u) (testedC p (sg σ j) (decide (2 ≤ j)) u)
      (freeC p (sg σ (otherLo i j)) (decide (otherLo i j<2)) u)
      (freeC p (sg σ (otherHi i j)) (decide (otherHi i j<2)) u)‖ ≤
      ν⁻¹*(C/dispersionWeight u*(C/dispersionWeight u))*1*ν⁻¹ := a.trans (by gcongr)
  have z : 0 ≤ ν⁻¹*(C/dispersionWeight u*(C/dispersionWeight u))*1*ν⁻¹ := by positivity
  calc _ ≤ 1*(ν⁻¹*(C/dispersionWeight u*(C/dispersionWeight u))*1*ν⁻¹)*1 :=
        (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul (reflOp_norm _) a'
          (norm_nonneg _) zero_le_one)) (reflOp_norm _) (norm_nonneg _) (by positivity))
    _ = _ := by rw [this]; ring

/-- **The pair operator is continuous in time.** -/
theorem pairOpU_continuous (p : 0<ν) (σ : Bool) (i j : Fin 4) : Continuous (fun u => pairOpU p u σ i j) := by
  unfold pairOpU
  exact (continuous_const.mul (crossOpC_continuous (testedC p _ _).continuous (testedC p _ _).continuous
    (freeC p _ _).continuous (freeC p _ _).continuous)).mul continuous_const

end
end SlabHeat3D
