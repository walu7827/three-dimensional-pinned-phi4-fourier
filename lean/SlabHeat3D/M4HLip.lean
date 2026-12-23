import SlabHeat3D.Loss208Cube

/-!
# M4: the return kernel `h_t` is Lipschitz in `k` with constant `C(1+t)` (input of le:gr-fourier)

growing.tex, le:gr-fourier, proof: "Every first derivative in `k` of the
truncated integrand is at most `C(1+T)^C`: differentiating the oscillating phase
adds one factor of time." The integrand is `h_t(k)e^{-isΩ(k)t}` with
`h_t=\sum_xe^{-ik·x}H_t(x)^3` (dressed.tex), the triple convolution of
`H_t\hat{}(k)=\cos(tΩ(k))/Ω(k)^2`.

`h_conv`: `h_t(k)=∫∫L(k_2)L(k_3)L(-(k+k_2+k_3))`, `L=\cos(tΩ)/Ω^2`, obtained
from the tested identity `cube_test208` and continuity.
-/

namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped ComplexConjugate
variable {ν : ℝ}

instance m4WaveHaarOpenPos : waveHaar.IsOpenPosMeasure := by unfold waveHaar; infer_instance

instance m4WaveLawOpenPos : waveLaw.IsOpenPosMeasure := by
  unfold waveLaw
  haveI : (waveHaar.prod waveHaar).IsOpenPosMeasure := Measure.prod.instIsOpenPosMeasure
  exact Measure.prod.instIsOpenPosMeasure

/-- Two continuous functions with the same pairings against all continuous tests agree. -/
theorem wave_test_unique {g₁ g₂ : SlabWave → ℂ} (h₁ : Continuous g₁) (h₂ : Continuous g₂)
    (h : ∀ f : SlabWave → ℂ,Continuous f → ∫ k,f k*g₁ k ∂waveLaw=∫ k,f k*g₂ k ∂waveLaw) : g₁=g₂ := by
  set d := fun k => g₁ k-g₂ k
  have hd : Continuous d := h₁.sub h₂
  have i : ∀ g : SlabWave → ℂ,Continuous g → Integrable g waveLaw := fun g c =>
    c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have e := h (fun k => conj (d k)) (Complex.continuous_conj.comp hd)
  have z : ∫ k,(Complex.normSq (d k):ℂ) ∂waveLaw=0 := by
    have : ∀ k,(Complex.normSq (d k):ℂ)=conj (d k)*g₁ k-conj (d k)*g₂ k := fun k => by
      rw [Complex.normSq_eq_conj_mul_self,← mul_sub]
    simp only [this]
    have i1 : Integrable (fun k => conj (d k)*g₁ k) waveLaw := i _ ((Complex.continuous_conj.comp hd).mul h₁)
    have i2 : Integrable (fun k => conj (d k)*g₂ k) waveLaw := i _ ((Complex.continuous_conj.comp hd).mul h₂)
    rw [integral_sub i1 i2]
    exact sub_eq_zero.mpr e
  rw [integral_complex_ofReal] at z
  have z' : ∫ k,Complex.normSq (d k) ∂waveLaw=0 := by exact_mod_cast z
  have hc : Continuous fun k => Complex.normSq (d k) := Complex.continuous_normSq.comp hd
  have := (integral_eq_zero_iff_of_nonneg (fun k => Complex.normSq_nonneg _) (hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))).mp z'
  have h0 : (fun k => Complex.normSq (d k))=fun _ => 0 := (Continuous.ae_eq_iff_eq waveLaw hc continuous_const).mp this
  funext k
  have := congrFun h0 k
  simp only [Complex.normSq_eq_zero] at this
  exact sub_eq_zero.mp this

/-- The one-leg symbol `L_t(k)=\cos(tΩ(k))/Ω(k)^2`. -/
def legL (ν t : ℝ) (k : SlabWave) : ℂ := link205 ν t (0,k)

/-- The triple convolution `∫∫L(k_2)L(k_3)L(-(k+k_2+k_3))`. -/
def conv3 (ν t : ℝ) (k : SlabWave) : ℂ :=
  ∫ q,legL ν t q.1*legL ν t q.2*legL ν t (-(k+(q.1+q.2))) ∂(waveLaw.prod waveLaw)

theorem legL_cont (p : 0<ν) (t : ℝ) : Continuous (legL ν t) := by
  have h := (link_cont205 p).comp (continuous_const.prodMk continuous_id : Continuous fun k : SlabWave => (t,k))
  exact h

theorem conv3_cont (p : 0<ν) (t : ℝ) : Continuous (conv3 ν t) := by
  have hL := legL_cont p t
  have hf : Continuous (fun x : SlabWave × (SlabWave × SlabWave) =>
      legL ν t x.2.1*legL ν t x.2.2*legL ν t (-(x.1+(x.2.1+x.2.2)))) := by fun_prop
  have := continuous_parametric_integral_of_continuous (μ:=waveLaw.prod waveLaw) (f:=fun k q =>
    legL ν t q.1*legL ν t q.2*legL ν t (-(k+(q.1+q.2)))) hf isCompact_univ
  simpa only [Measure.restrict_univ] using this

/-- **`h_t` is the triple convolution of `L_t`.** -/
theorem h_conv (p : 0<ν) (t : ℝ) : h205 ν t=conv3 ν t := by
  have hL := legL_cont p t
  have hh : Continuous (h205 ν t) := by
    have h := (h_cont205 p).comp (continuous_const.prodMk continuous_id : Continuous fun k : SlabWave => (t,k))
    exact h
  refine wave_test_unique hh (conv3_cont p t) fun f hf => ?_
  rw [cube_test208 p hf t]
  have hF : Continuous (fun k : FreeWaves => f k.1*link205 ν t (0,k.2.1)*link205 ν t (0,k.2.2)*
      link205 ν t (0,lastWave k)) := by
    have := legL_cont p t
    show Continuous fun k : FreeWaves => f k.1*legL ν t k.2.1*legL ν t k.2.2*legL ν t (-(k.1+(k.2.1+k.2.2)))
    fun_prop
  have hi : Integrable (fun k : FreeWaves => f k.1*link205 ν t (0,k.2.1)*link205 ν t (0,k.2.2)*
      link205 ν t (0,lastWave k)) freeLaw := by
    haveI : IsFiniteMeasure freeLaw := by unfold freeLaw; infer_instance
    exact hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold freeLaw at hi ⊢
  rw [integral_prod _ hi]
  refine integral_congr_ae (Eventually.of_forall fun k => ?_)
  simp only [conv3,legL,lastWave]
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun q => by ring)

/-- The chord sum `∑_i|e^{ik_i}-e^{ik'_i}|`. -/
def chordSum (k k' : SlabWave) : ℝ :=
  ‖fourier 1 k.1-fourier 1 k'.1‖+(‖fourier 1 k.2.1-fourier 1 k'.2.1‖+‖fourier 1 k.2.2-fourier 1 k'.2.2‖)

theorem chordSum_nonneg (k k' : SlabWave) : 0 ≤ chordSum k k' := by unfold chordSum; positivity

theorem omega_sq (p : 0<ν) (k : SlabWave) :
    bareFrequency ν (0,k)^2=ν^2+6-2*((fourier 1 k.1).re+((fourier 1 k.2.1).re+(fourier 1 k.2.2).re)) := by
  rw [bare_frequency_square p]; simp only [limitingNormalMass]; ring

theorem omega_ge (p : 0<ν) (k : SlabWave) : ν ≤ bareFrequency ν (0,k) := by
  have h (x : WaveCircle) : (fourier 1 x).re ≤ 1 := (Complex.re_le_norm _).trans_eq (Circle.norm_coe _)
  have e := omega_sq p k
  have : ν^2 ≤ bareFrequency ν (0,k)^2 := by
    rw [e]; nlinarith [h k.1,h k.2.1,h k.2.2]
  have h0 : 0 ≤ bareFrequency ν (0,k) := Real.sqrt_nonneg _
  nlinarith

theorem omega_sq_lip (p : 0<ν) (k k' : SlabWave) :
    |bareFrequency ν (0,k)^2-bareFrequency ν (0,k')^2| ≤ 2*chordSum k k' := by
  rw [omega_sq p,omega_sq p]
  have r (a b : WaveCircle) : |(fourier 1 a).re-(fourier 1 b).re| ≤ ‖fourier 1 a-fourier 1 b‖ := by
    rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _
  have h1 := r k.1 k'.1; have h2 := r k.2.1 k'.2.1; have h3 := r k.2.2 k'.2.2
  unfold chordSum
  rw [abs_le] at h1 h2 h3 ⊢
  constructor <;> nlinarith

/-- `|\cos(ta)/a^2-\cos(tb)/b^2|≤(|t|/(2ν^3)+1/ν^4)|a^2-b^2|` for `a,b≥ν>0`. -/
theorem cos_quot_lip (p : 0<ν) (t : ℝ) {a b : ℝ} (ha : ν ≤ a) (hb : ν ≤ b) :
    |Real.cos (t*a)/a^2-Real.cos (t*b)/b^2| ≤ (abs t/(2*ν^3)+1/ν^4)*abs (a^2-b^2) := by
  have a0 : 0<a := p.trans_le ha
  have b0 : 0<b := p.trans_le hb
  have hab : abs (a-b) ≤ abs (a^2-b^2)/(2*ν) := by
    rw [le_div_iff₀ (by positivity),show a^2-b^2=(a-b)*(a+b) by ring,abs_mul,abs_of_pos (by linarith : 0<a+b)]
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have e : Real.cos (t*a)/a^2-Real.cos (t*b)/b^2=(Real.cos (t*a)-Real.cos (t*b))/a^2+
      Real.cos (t*b)*(b^2-a^2)/(a^2*b^2) := by field_simp; ring
  rw [e]
  have h1 : |(Real.cos (t*a)-Real.cos (t*b))/a^2| ≤ abs t/(2*ν^3)*abs (a^2-b^2) := by
    rw [abs_div,abs_of_pos (by positivity : 0<a^2)]
    have c := Real.abs_cos_sub_cos_le (t*a) (t*b)
    rw [← mul_sub,abs_mul] at c
    have : abs (Real.cos (t*a)-Real.cos (t*b)) ≤ abs t*(abs (a^2-b^2)/(2*ν)) :=
      c.trans (mul_le_mul_of_nonneg_left hab (abs_nonneg _))
    rw [div_le_iff₀ (by positivity)]
    have hν2 : ν^2 ≤ a^2 := by nlinarith
    calc abs (Real.cos (t*a)-Real.cos (t*b)) ≤ abs t*(abs (a^2-b^2)/(2*ν)) := this
      _ = abs t/(2*ν^3)*abs (a^2-b^2)*ν^2 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hν2 (by positivity)
  have h2 : |Real.cos (t*b)*(b^2-a^2)/(a^2*b^2)| ≤ 1/ν^4*abs (a^2-b^2) := by
    rw [abs_div,abs_mul,abs_of_pos (by positivity : 0<a^2*b^2),abs_sub_comm (b^2)]
    have hc := Real.abs_cos_le_one (t*b)
    have hν4 : ν^4 ≤ a^2*b^2 := by
      have : ν^2 ≤ a^2 := by nlinarith
      have : ν^2 ≤ b^2 := by nlinarith
      nlinarith
    rw [div_le_iff₀ (by positivity)]
    calc abs (Real.cos (t*b))*abs (a^2-b^2) ≤ 1*abs (a^2-b^2) := mul_le_mul_of_nonneg_right hc (abs_nonneg _)
      _ = 1/ν^4*abs (a^2-b^2)*ν^4 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hν4 (by positivity)
  calc _ ≤ |(Real.cos (t*a)-Real.cos (t*b))/a^2|+|Real.cos (t*b)*(b^2-a^2)/(a^2*b^2)| := abs_add_le _ _
    _ ≤ _ := by rw [add_mul]; exact add_le_add h1 h2

/-- The Lipschitz constant `c_t=2(|t|/(2ν^3)+1/ν^4)` of `L_t` in the chord sum. -/
def legLip (ν t : ℝ) : ℝ := 2*(abs t/(2*ν^3)+1/ν^4)

/-- **`L_t` is Lipschitz in the chord sum with constant `C(1+|t|)`.** -/
theorem legL_lip (p : 0<ν) (t : ℝ) (k k' : SlabWave) :
    ‖legL ν t k-legL ν t k'‖ ≤ legLip ν t*chordSum k k' := by
  unfold legL
  rw [link_cos205 p,link_cos205 p]
  have := cos_quot_lip p t (omega_ge p k) (omega_ge p k')
  have e : (Real.cos (t*bareFrequency ν (0,k)):ℂ)/(bareFrequency ν (0,k):ℂ)^2-
      (Real.cos (t*bareFrequency ν (0,k')):ℂ)/(bareFrequency ν (0,k'):ℂ)^2=
      ((Real.cos (t*bareFrequency ν (0,k))/bareFrequency ν (0,k)^2-
        Real.cos (t*bareFrequency ν (0,k'))/bareFrequency ν (0,k')^2 : ℝ):ℂ) := by push_cast; ring
  rw [e,Complex.norm_real,Real.norm_eq_abs]
  refine this.trans ?_
  unfold legLip
  have := omega_sq_lip p k k'
  have hc : 0 ≤ abs t/(2*ν^3)+1/ν^4 := by positivity
  nlinarith

theorem chord_shift (x y a : WaveCircle) :
    ‖fourier 1 (-(x+a))-fourier 1 (-(y+a))‖=‖fourier 1 x-fourier 1 y‖ := by
  have ng (m : ℤ) (x : WaveCircle) : fourier m (-x)=conj (fourier m x) := by
    rw [fourier_apply,smul_neg]
    exact fourier_neg'
  have ad (x a : WaveCircle) : fourier 1 (x+a)=fourier 1 x*fourier 1 a := by
    simp_rw [fourier_apply,zsmul_add,AddCircle.toCircle_add,Circle.coe_mul]
  rw [ng,ng,ad,ad,← map_sub,Complex.norm_conj,← sub_mul,norm_mul,
    show ‖(fourier 1 a : ℂ)‖=1 from Circle.norm_coe _,mul_one]

theorem chordSum_shift (k k' a : SlabWave) : chordSum (-(k+a)) (-(k'+a))=chordSum k k' := by
  unfold chordSum
  simp only [Prod.fst_neg,Prod.snd_neg,Prod.fst_add,Prod.snd_add,chord_shift]

/-- **`h_t` is Lipschitz in the chord sum**, with constant `ν^{-4}c_t=C(1+|t|)`. -/
theorem h_lip (p : 0<ν) (t : ℝ) (k k' : SlabWave) :
    ‖h205 ν t k-h205 ν t k'‖ ≤ (1/ν^2)^2*legLip ν t*chordSum k k' := by
  rw [h_conv p]
  have hL := legL_cont p t
  have hb : ∀ q,‖legL ν t q‖ ≤ 1/ν^2 := fun q => link_bound205 p t q
  have i : ∀ k : SlabWave,Integrable (fun q : SlabWave × SlabWave =>
      legL ν t q.1*legL ν t q.2*legL ν t (-(k+(q.1+q.2)))) (waveLaw.prod waveLaw) := by
    intro k
    exact (show Continuous (fun q : SlabWave × SlabWave =>
      legL ν t q.1*legL ν t q.2*legL ν t (-(k+(q.1+q.2)))) by fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold conv3
  rw [← integral_sub (i k) (i k')]
  have hpt : ∀ q : SlabWave × SlabWave,‖legL ν t q.1*legL ν t q.2*legL ν t (-(k+(q.1+q.2)))-
      legL ν t q.1*legL ν t q.2*legL ν t (-(k'+(q.1+q.2)))‖ ≤ (1/ν^2)^2*legLip ν t*chordSum k k' := by
    intro q
    rw [← mul_sub,norm_mul,norm_mul]
    have l := legL_lip p t (-(k+(q.1+q.2))) (-(k'+(q.1+q.2)))
    rw [chordSum_shift] at l
    have h1 := hb q.1; have h2 := hb q.2
    have n1 := norm_nonneg (legL ν t q.1); have n2 := norm_nonneg (legL ν t q.2)
    have n3 := norm_nonneg (legL ν t (-(k+(q.1+q.2)))-legL ν t (-(k'+(q.1+q.2))))
    calc ‖legL ν t q.1‖*‖legL ν t q.2‖*‖legL ν t (-(k+(q.1+q.2)))-legL ν t (-(k'+(q.1+q.2)))‖
        ≤ (1/ν^2)*(1/ν^2)*(legLip ν t*chordSum k k') :=
          mul_le_mul (mul_le_mul h1 h2 n2 (by positivity)) l n3 (by positivity)
      _ = _ := by ring
  have := norm_integral_le_of_norm_le_const (μ:=waveLaw.prod waveLaw) (Eventually.of_forall hpt)
  simpa [measureReal_def] using this

end

end SlabHeat3D.EulerSum
