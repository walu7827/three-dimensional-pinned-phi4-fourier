import SlabHeat3D.WaveConvolution
import SlabHeat3D.ClosedWaves

/-! # The fixed-time cross term as a convolution form

Paper (proof of Proposition pr:gap): "integration of the two unused legs
gives a convolution in a signed sum of the two tested wave vectors. Up to
bounded multipliers and reflections its operator norm is bounded by the
product of two Fourier suprema."

`∫ a(k₀)b(k₁)φ(k₂)ψ(k₀+k₁-k₂) dk = ∬ a(x)b(y)(φ⋆ψ)(x+y)`, and the
coefficients of `φ⋆ψ` are the products of those of `φ` and `ψ`.
-/

namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
open scoped Real ComplexConjugate InnerProductSpace
local notation "H" => Lp ℂ 2 waveLaw
local notation "P" => waveLaw.prod waveLaw

theorem integrable_wave {f : SlabWave → ℂ} (hf : Continuous f) : Integrable f waveLaw :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem integrable_pair {f : SlabWave × SlabWave → ℂ} (hf : Continuous f) : Integrable f P :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Convolution on the wave torus. -/
def wconv (φ ψ : SlabWave → ℂ) (w : SlabWave) : ℂ := ∫ z,φ z*ψ (w-z) ∂waveLaw

theorem wconv_cont {φ ψ : SlabWave → ℂ} (hφ : Continuous φ) (hψ : Continuous ψ) :
    Continuous (wconv φ ψ) := by
  have c : Continuous (fun q : SlabWave × SlabWave => φ q.2*ψ (q.1-q.2)) :=
    (hφ.comp continuous_snd).mul (hψ.comp (continuous_fst.sub continuous_snd))
  have := continuous_parametric_integral_of_continuous (μ:=waveLaw)
    (f:=fun w z => φ z*ψ (w-z)) c isCompact_univ
  simpa [wconv,Measure.restrict_univ] using this

/-- The Fourier coefficient `∫ f·conj(e_n)`. -/
def waveHat (f : SlabWave → ℂ) (n : RelativeStep) : ℂ := ∫ x,f x*conj (stepWave n x) ∂waveLaw

/-- **The coefficients of a convolution are products.** -/
theorem wconv_hat {φ ψ : SlabWave → ℂ} (hφ : Continuous φ) (hψ : Continuous ψ) (n : RelativeStep) :
    waveHat (wconv φ ψ) n=waveHat φ n*waveHat ψ n := by
  have ce : Continuous (fun w => conj (stepWave n w)) := Complex.continuous_conj.comp (stepWave_cont n)
  unfold waveHat wconv
  simp_rw [← integral_mul_const]
  have ip : Integrable (Function.uncurry fun (w z : SlabWave) => φ z*ψ (w-z)*conj (stepWave n w)) P :=
    integrable_pair (((hφ.comp continuous_snd).mul
      (hψ.comp (continuous_fst.sub continuous_snd))).mul (ce.comp continuous_fst))
  rw [integral_integral_swap ip]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  have shift := integral_add_right_eq_self (μ:=waveLaw)
    (fun w => φ z*ψ (w-z)*conj (stepWave n w)) z
  simp only [add_sub_cancel_right] at shift
  rw [← shift]
  have e (v : SlabWave) : φ z*ψ v*conj (stepWave n (v+z))=
      (φ z*conj (stepWave n z))*(ψ v*conj (stepWave n v)) := by
    rw [stepWave_arg_add,map_mul]; ring
  simp_rw [e]
  rw [integral_const_mul]

theorem memLp_wave {f : SlabWave → ℂ} (hf : Continuous f) : MemLp f 2 waveLaw := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C (Eventually.of_forall fun x => hC x (mem_univ x))

/-- **The fixed-time cross term is a convolution form.** -/
theorem cross_conv {a b φ ψ : SlabWave → ℂ} (ha : Continuous a) (hb : Continuous b)
    (hφ : Continuous φ) (hψ : Continuous ψ) :
    ∫ k,a k.1*b k.2.1*φ k.2.2*ψ (k.1+k.2.1-k.2.2) ∂freeLaw=
      convForm ha hb ((memLp_wave (wconv_cont hφ hψ)).toLp _) := by
  unfold convForm
  rw [L2.inner_def]
  have h1 := (memLp_tensor (Complex.continuous_conj.comp ha) (Complex.continuous_conj.comp hb)).coeFn_toLp
  have h2 : (addLift ((memLp_wave (wconv_cont hφ hψ)).toLp _) : SlabWave × SlabWave → ℂ) =ᵐ[P]
      fun z => wconv φ ψ (z.1+z.2) := by
    have := Lp.coeFn_compMeasurePreserving ((memLp_wave (wconv_cont hφ hψ)).toLp _) wave_add_preserving
    filter_upwards [this,wave_add_preserving.quasiMeasurePreserving.ae
      (memLp_wave (wconv_cont hφ hψ)).coeFn_toLp] with z e f
    exact e.trans f
  rw [integral_congr_ae (g:=fun z : SlabWave × SlabWave => a z.1*b z.2*wconv φ ψ (z.1+z.2))]
  swap
  · filter_upwards [h1,h2] with z e f
    rw [RCLike.inner_apply,e,f]
    simp only [Function.comp_apply,map_mul,Complex.conj_conj]
    ring
  -- both sides as iterated integrals
  have c3 : Continuous (fun k : FreeWaves => a k.1*b k.2.1*φ k.2.2*ψ (k.1+k.2.1-k.2.2)) := by
    fun_prop
  unfold freeLaw
  have ip2 : Integrable (fun z : SlabWave × SlabWave => a z.1*b z.2*wconv φ ψ (z.1+z.2)) P :=
    integrable_pair (((ha.comp continuous_fst).mul (hb.comp continuous_snd)).mul
      ((wconv_cont hφ hψ).comp (continuous_fst.add continuous_snd)))
  rw [integral_prod _ (c3.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    integral_prod _ ip2]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  have c2 : Continuous (fun q : SlabWave × SlabWave => a x*b q.1*φ q.2*ψ (x+q.1-q.2)) := by fun_prop
  rw [integral_prod _ (integrable_pair c2)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  unfold wconv
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  ring_nf

/-- **The cross bound**: the product of two Fourier suprema. -/
theorem cross_conv_le {a b φ ψ : SlabWave → ℂ} (ha : Continuous a) (hb : Continuous b)
    (hφ : Continuous φ) (hψ : Continuous ψ) {S T : ℝ} (hS : ∀ n,‖waveHat φ n‖ ≤ S)
    (hT : ∀ n,‖waveHat ψ n‖ ≤ T) :
    ‖∫ k,a k.1*b k.2.1*φ k.2.2*ψ (k.1+k.2.1-k.2.2) ∂freeLaw‖ ≤
      S*T*(‖(memLp_wave ha).toLp a‖*‖(memLp_wave hb).toLp b‖) := by
  rw [cross_conv ha hb hφ hψ]
  refine convForm_le ha hb _ (fun n => ?_) _ _
  have T0 : 0 ≤ T := (norm_nonneg _).trans (hT 0)
  rw [waveBasis_repr]
  have e : (∫ k,((memLp_wave (wconv_cont hφ hψ)).toLp (wconv φ ψ) : SlabWave → ℂ) k*conj (stepWave n k) ∂waveLaw)=
      waveHat (wconv φ ψ) n := by
    unfold waveHat
    apply integral_congr_ae
    filter_upwards [(memLp_wave (wconv_cont hφ hψ)).coeFn_toLp] with k e
    rw [e]
  rw [e,wconv_hat hφ hψ,norm_mul]
  exact mul_le_mul (hS n) (hT n) (norm_nonneg _) ((norm_nonneg _).trans (hS n))

end
end SlabHeat3D
