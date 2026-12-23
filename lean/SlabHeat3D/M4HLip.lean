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

end

end SlabHeat3D.EulerSum
