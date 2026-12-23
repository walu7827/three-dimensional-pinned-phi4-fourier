import SlabHeat3D.M4HLip

/-!
# M4: the truncated leg symbol `d_s^T` is Lipschitz in `k` with constant `C(1+T)^2`

growing.tex, before le:gr-fourier: "Let `d_s^T(k)` be the symbol `d_s` of
(dr-dleg) with the time integral cut at `T`", where (dressed.tex)
`d_s=-3is\\,h_0/Ω-3∫_0^∞h_te^{-isΩt}dt`. Proof of le:gr-fourier: "Every first
derivative in `k` of the truncated integrand is at most `C(1+T)^C`:
differentiating the oscillating phase adds one factor of time."

`dT_lip`: `|d_s^T(k)-d_s^T(k')|≤K_T∑_i|e^{ik_i}-e^{ik'_i}|`, `K_T=C(1+T)^2`, from
`h_lip` (`h_t` Lipschitz with constant `C(1+t)`), `|h_t|≤ν^{-6}`, and
`|e^{-isΩt}-e^{-isΩ't}|≤t|Ω-Ω'|`.
-/

namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped ComplexConjugate
variable {ν : ℝ}

/-- The frequency `Ω(k)`. -/
abbrev om (ν : ℝ) (k : SlabWave) : ℝ := bareFrequency ν (0,k)

/-- **The truncated symbol** `d_s^T(k)=-3is\\,h_0/Ω-3∫_0^Th_te^{-isΩt}dt`. -/
def dT (ν T : ℝ) (k : SlabWave) (s : Bool) : ℂ :=
  -3*Complex.I*(waveSign s:ℂ)*h205 ν 0 k/(om ν k:ℂ)-
    3*∫ t in (0)..T,h205 ν t k*Complex.exp (lineRate (om ν k) s*t)

theorem h_bound (p : 0<ν) (t : ℝ) (k : SlabWave) : ‖h205 ν t k‖ ≤ (1/ν^2)^3 := by
  rw [h_conv p]
  have hb : ∀ q,‖legL ν t q‖ ≤ 1/ν^2 := fun q => link_bound205 p t q
  have hpt : ∀ q : SlabWave × SlabWave,‖legL ν t q.1*legL ν t q.2*legL ν t (-(k+(q.1+q.2)))‖ ≤ (1/ν^2)^3 := by
    intro q
    rw [norm_mul,norm_mul,show (1/ν^2)^3=1/ν^2*(1/ν^2)*(1/ν^2) by ring]
    exact mul_le_mul (mul_le_mul (hb _) (hb _) (norm_nonneg _) (by positivity)) (hb _) (norm_nonneg _) (by positivity)
  have := norm_integral_le_of_norm_le_const (μ:=waveLaw.prod waveLaw) (Eventually.of_forall hpt)
  unfold conv3
  simpa [measureReal_def] using this

theorem om_lip (p : 0<ν) (k k' : SlabWave) : abs (om ν k-om ν k') ≤ chordSum k k'/ν := by
  have a := omega_ge p k; have b := omega_ge p k'
  have h := omega_sq_lip p k k'
  rw [le_div_iff₀ p]
  have e : om ν k^2-om ν k'^2=(om ν k-om ν k')*(om ν k+om ν k') := by ring
  rw [e,abs_mul,abs_of_pos (by unfold om at *; linarith : 0<om ν k+om ν k')] at h
  have : abs (om ν k-om ν k')*(2*ν) ≤ abs (om ν k-om ν k')*(om ν k+om ν k') :=
    mul_le_mul_of_nonneg_left (by unfold om at *; linarith) (abs_nonneg _)
  nlinarith

theorem exp_phase_lip (a b t : ℝ) (s : Bool) :
    ‖Complex.exp (lineRate a s*t)-Complex.exp (lineRate b s*t)‖ ≤ abs t*abs (a-b) := by
  have e : ∀ w : ℝ,lineRate w s*t=Complex.I*((-(waveSign s*w*t) : ℝ):ℂ) := fun w => by
    unfold lineRate; push_cast; ring
  rw [e,e]
  set X : ℝ := -(waveSign s*a*t); set Y : ℝ := -(waveSign s*b*t)
  have f : Complex.exp (Complex.I*X)-Complex.exp (Complex.I*Y)=
      Complex.exp (Complex.I*Y)*(Complex.exp (Complex.I*((X-Y:ℝ):ℂ))-1) := by
    rw [mul_sub,← Complex.exp_add,mul_one]; congr 2; push_cast; ring
  rw [f,norm_mul,Complex.norm_exp_I_mul_ofReal,one_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans (le_of_eq ?_)
  have hs : abs (waveSign s)=1 := by cases s <;> simp [waveSign]
  simp only [Real.norm_eq_abs,X,Y]
  rw [show -(waveSign s*a*t)- -(waveSign s*b*t)=-(waveSign s*t*(a-b)) by ring,abs_neg,abs_mul,abs_mul,hs]
  ring

theorem legLip_mono (p : 0<ν) {t T : ℝ} (h : abs t ≤ T) : legLip ν t ≤ legLip ν T := by
  unfold legLip
  have : abs t/(2*ν^3) ≤ abs T/(2*ν^3) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact h.trans (le_abs_self T)
  linarith

/-- The Lipschitz constant of `d_s^T`. -/
def dLip (ν T : ℝ) : ℝ :=
  3*((1/ν^2)^2*legLip ν 0/ν+(1/ν^2)^3/ν^3)+3*T*((1/ν^2)^2*legLip ν T+(1/ν^2)^3*T/ν)

/-- **`d_s^T` is Lipschitz in the chord sum with constant `C(1+T)^2`.** -/
theorem dT_lip (p : 0<ν) {T : ℝ} (hT : 0 ≤ T) (s : Bool) (k k' : SlabWave) :
    ‖dT ν T k s-dT ν T k' s‖ ≤ dLip ν T*chordSum k k' := by
  have c0 := chordSum_nonneg k k'
  have a := omega_ge p k; have b := omega_ge p k'
  have a0 : 0<om ν k := p.trans_le a
  have b0 : 0<om ν k' := p.trans_le b
  have hs : ‖(waveSign s:ℂ)‖=1 := by cases s <;> simp [waveSign]
  have hL0 : 0 ≤ legLip ν T := by unfold legLip; positivity
  -- the equal-time term
  have t1 : ‖h205 ν 0 k/(om ν k:ℂ)-h205 ν 0 k'/(om ν k':ℂ)‖ ≤
      ((1/ν^2)^2*legLip ν 0/ν+(1/ν^2)^3/ν^3)*chordSum k k' := by
    have e : h205 ν 0 k/(om ν k:ℂ)-h205 ν 0 k'/(om ν k':ℂ)=(h205 ν 0 k-h205 ν 0 k')/(om ν k:ℂ)+
        h205 ν 0 k'*(((om ν k'-om ν k)/(om ν k*om ν k') : ℝ):ℂ) := by
      have ak : (om ν k:ℂ) ≠ 0 := by exact_mod_cast a0.ne'
      have bk : (om ν k':ℂ) ≠ 0 := by exact_mod_cast b0.ne'
      push_cast; field_simp; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_div,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos a0,abs_div,abs_of_pos (mul_pos a0 b0)]
    have l := h_lip p 0 k k'
    have hb := h_bound p 0 k'
    have ol := om_lip p k' k
    rw [show chordSum k' k=chordSum k k' by unfold chordSum; rw [norm_sub_rev (fourier 1 k'.1),
      norm_sub_rev (fourier 1 k'.2.1),norm_sub_rev (fourier 1 k'.2.2)]] at ol
    have i1 : ‖h205 ν 0 k-h205 ν 0 k'‖/om ν k ≤ (1/ν^2)^2*legLip ν 0*chordSum k k'/ν := by
      rw [div_le_div_iff₀ a0 p]
      have : ‖h205 ν 0 k-h205 ν 0 k'‖*ν ≤ ‖h205 ν 0 k-h205 ν 0 k'‖*om ν k :=
        mul_le_mul_of_nonneg_left a (norm_nonneg _)
      nlinarith [norm_nonneg (h205 ν 0 k-h205 ν 0 k')]
    have i2 : ‖h205 ν 0 k'‖*(abs (om ν k'-om ν k)/(om ν k*om ν k')) ≤ (1/ν^2)^3*(chordSum k k'/ν/ν^2) := by
      apply mul_le_mul hb _ (by positivity) (by positivity)
      rw [div_le_div_iff₀ (mul_pos a0 b0) (by positivity)]
      have : ν^2 ≤ om ν k*om ν k' := by nlinarith
      have hc : 0 ≤ chordSum k k'/ν := by positivity
      calc abs (om ν k'-om ν k)*ν^2 ≤ chordSum k k'/ν*ν^2 := mul_le_mul_of_nonneg_right ol (by positivity)
        _ ≤ chordSum k k'/ν*(om ν k*om ν k') := mul_le_mul_of_nonneg_left this hc
    have : (1/ν^2)^2*legLip ν 0*chordSum k k'/ν+(1/ν^2)^3*(chordSum k k'/ν/ν^2)=
        ((1/ν^2)^2*legLip ν 0/ν+(1/ν^2)^3/ν^3)*chordSum k k' := by field_simp
    linarith
  -- the time integral
  have t2 : ‖(∫ t in (0)..T,h205 ν t k*Complex.exp (lineRate (om ν k) s*t))-
      ∫ t in (0)..T,h205 ν t k'*Complex.exp (lineRate (om ν k') s*t)‖ ≤
      T*((1/ν^2)^2*legLip ν T+(1/ν^2)^3*T/ν)*chordSum k k' := by
    have ci : ∀ k : SlabWave,IntervalIntegrable (fun t => h205 ν t k*Complex.exp (lineRate (om ν k) s*t))
        volume 0 T := by
      intro k
      apply Continuous.intervalIntegrable
      have h1 : Continuous fun t => h205 ν t k := by
        have h := (h_cont205 p).comp (continuous_id.prodMk continuous_const : Continuous fun t : ℝ => (t,k))
        exact h
      exact h1.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
    rw [← intervalIntegral.integral_sub (ci k) (ci k')]
    have hpt : ∀ t ∈ Set.uIoc 0 T,‖h205 ν t k*Complex.exp (lineRate (om ν k) s*t)-
        h205 ν t k'*Complex.exp (lineRate (om ν k') s*t)‖ ≤
        ((1/ν^2)^2*legLip ν T+(1/ν^2)^3*T/ν)*chordSum k k' := by
      intro t ht
      rw [Set.uIoc_of_le hT] at ht
      have tt : abs t ≤ T := by rw [abs_of_pos ht.1]; exact ht.2
      have e : h205 ν t k*Complex.exp (lineRate (om ν k) s*t)-h205 ν t k'*Complex.exp (lineRate (om ν k') s*t)=
          (h205 ν t k-h205 ν t k')*Complex.exp (lineRate (om ν k) s*t)+
          h205 ν t k'*(Complex.exp (lineRate (om ν k) s*t)-Complex.exp (lineRate (om ν k') s*t)) := by ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      have hu : ‖Complex.exp (lineRate (om ν k) s*t)‖=1 := by
        have : lineRate (om ν k) s*t=Complex.I*((-(waveSign s*om ν k*t) : ℝ):ℂ) := by unfold lineRate; push_cast; ring
        rw [this,Complex.norm_exp_I_mul_ofReal]
      rw [norm_mul,norm_mul,hu,mul_one]
      have l := (h_lip p t k k').trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (legLip_mono p tt) (by positivity)) c0)
      have hb := h_bound p t k'
      have ex := exp_phase_lip (om ν k) (om ν k') t s
      have ol := om_lip p k k'
      have : ‖Complex.exp (lineRate (om ν k) s*t)-Complex.exp (lineRate (om ν k') s*t)‖ ≤ T*(chordSum k k'/ν) :=
        ex.trans (mul_le_mul tt ol (abs_nonneg _) hT)
      have m := mul_le_mul hb this (norm_nonneg _) (by positivity)
      have : (1/ν^2)^3*(T*(chordSum k k'/ν))=(1/ν^2)^3*T/ν*chordSum k k' := by field_simp
      nlinarith
    have := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [sub_zero,abs_of_nonneg hT] at this
    linarith
  unfold dT dLip
  have e : -3*Complex.I*(waveSign s:ℂ)*h205 ν 0 k/(om ν k:ℂ)-
      3*(∫ t in (0)..T,h205 ν t k*Complex.exp (lineRate (om ν k) s*t))-
      (-3*Complex.I*(waveSign s:ℂ)*h205 ν 0 k'/(om ν k':ℂ)-
      3*∫ t in (0)..T,h205 ν t k'*Complex.exp (lineRate (om ν k') s*t))=
      (-3*Complex.I*(waveSign s:ℂ))*(h205 ν 0 k/(om ν k:ℂ)-h205 ν 0 k'/(om ν k':ℂ))-
      3*((∫ t in (0)..T,h205 ν t k*Complex.exp (lineRate (om ν k) s*t))-
        ∫ t in (0)..T,h205 ν t k'*Complex.exp (lineRate (om ν k') s*t)) := by ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul,norm_mul,norm_mul,hs,Complex.norm_I,norm_neg]
  have : ‖(3:ℂ)‖=3 := by simp
  rw [this]
  nlinarith

end

end SlabHeat3D.EulerSum
