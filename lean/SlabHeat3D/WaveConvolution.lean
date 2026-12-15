import SlabHeat3D.WaveBasis

/-! # A Fourier bound for convolution forms on the wave torus

Paper (proof of Proposition pr:gap): "For each cross term at fixed time,
integration of the two unused legs gives a convolution in a signed sum of
the two tested wave vectors. … its operator norm is bounded by the
product of two Fourier suprema."

For continuous `a,b` and `G ∈ L²`,
`|∬ a(x)b(y)G(x+y)| ≤ (sup_n |Ĝ(n)|) ‖a‖₂‖b‖₂`.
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

theorem fourier_arg_add (n : ℤ) (x y : WaveCircle) : fourier n (x+y)=fourier n x*fourier n y := by
  simp only [fourier_apply,smul_add,AddCircle.toCircle_add,Circle.coe_mul]

theorem stepWave_arg_add (n : RelativeStep) (x y : SlabWave) :
    stepWave n (x+y)=stepWave n x*stepWave n y := by
  simp only [stepWave,Prod.fst_add,Prod.snd_add,fourier_arg_add]; ring

instance : waveLaw.IsAddHaarMeasure := by unfold waveLaw waveHaar; infer_instance

theorem wave_add_preserving :
    MeasurePreserving (fun z : SlabWave × SlabWave => z.1+z.2) P waveLaw :=
  (measurePreserving_snd (μ:=waveLaw) (ν:=waveLaw)).comp (measurePreserving_prod_add waveLaw waveLaw)

/-- `G ↦ G(x+y)` on `L²`. -/
def addLift : H →L[ℂ] Lp ℂ 2 P :=
  (Lp.compMeasurePreservingₗᵢ ℂ (fun z : SlabWave × SlabWave => z.1+z.2) wave_add_preserving).toContinuousLinearMap

theorem memLp_tensor {a b : SlabWave → ℂ} (ha : Continuous a) (hb : Continuous b) :
    MemLp (fun z : SlabWave × SlabWave => a z.1*b z.2) 2 P := by
  have c : Continuous (fun z : SlabWave × SlabWave => a z.1*b z.2) :=
    (ha.comp continuous_fst).mul (hb.comp continuous_snd)
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn c.continuousOn
  exact MemLp.of_bound c.aestronglyMeasurable C (Eventually.of_forall fun x => hC x (mem_univ x))

/-- The convolution form `∬ a(x)b(y)G(x+y)`. -/
def convForm {a b : SlabWave → ℂ} (ha : Continuous a) (hb : Continuous b) (G : H) : ℂ :=
  ⟪(memLp_tensor (Complex.continuous_conj.comp ha) (Complex.continuous_conj.comp hb)).toLp _,addLift G⟫_ℂ

/-- The coefficient `∫ a e_n`. -/
def waveCoeff (a : SlabWave → ℂ) (n : RelativeStep) : ℂ := ∫ x,a x*stepWave n x ∂waveLaw

theorem convForm_step {a b : SlabWave → ℂ} (ha : Continuous a) (hb : Continuous b) (n : RelativeStep) :
    convForm ha hb (stepLp n)=waveCoeff a n*waveCoeff b n := by
  unfold convForm waveCoeff
  rw [L2.inner_def]
  have h1 := (memLp_tensor (Complex.continuous_conj.comp ha) (Complex.continuous_conj.comp hb)).coeFn_toLp
  have h2 : (addLift (stepLp n) : SlabWave × SlabWave → ℂ) =ᵐ[P] fun z => stepWave n (z.1+z.2) := by
    have := Lp.coeFn_compMeasurePreserving (stepLp n) wave_add_preserving
    filter_upwards [this,wave_add_preserving.quasiMeasurePreserving.ae (stepLp_ae n)] with z e f
    exact e.trans f
  rw [integral_congr_ae (g:=fun z : SlabWave × SlabWave => (a z.1*stepWave n z.1)*(b z.2*stepWave n z.2))]
  · exact integral_prod_mul (fun x => a x*stepWave n x) (fun y => b y*stepWave n y)
  filter_upwards [h1,h2] with z e f
  rw [RCLike.inner_apply,e,f,stepWave_arg_add]
  simp only [Function.comp_apply,map_mul,Complex.conj_conj]
  ring

theorem convForm_hasSum {a b : SlabWave → ℂ} (ha : Continuous a) (hb : Continuous b) (G : H) :
    HasSum (fun n => waveBasis.repr G n*(waveCoeff a n*waveCoeff b n)) (convForm ha hb G) := by
  let L : H →L[ℂ] ℂ := (innerSL ℂ ((memLp_tensor (Complex.continuous_conj.comp ha)
    (Complex.continuous_conj.comp hb)).toLp _)).comp addLift
  have := (waveBasis.hasSum_repr G).mapL L
  convert this using 1
  funext n
  simp only [map_smul,coe_waveBasis,smul_eq_mul]
  rw [← convForm_step ha hb n]
  rfl

theorem waveCoeff_inner {a : SlabWave → ℂ} (u : MemLp a 2 waveLaw) (n : RelativeStep) :
    waveCoeff a n=⟪stepLp (-n),u.toLp a⟫_ℂ := by
  unfold waveCoeff
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [stepLp_ae (-n),u.coeFn_toLp] with k e f
  rw [RCLike.inner_apply,e,f,stepWave_neg,Complex.conj_conj,mul_comm]

theorem waveCoeff_bessel {a : SlabWave → ℂ} (u : MemLp a 2 waveLaw) (F : Finset RelativeStep) :
    ∑ n ∈ F,‖waveCoeff a n‖^2 ≤ ‖u.toLp a‖^2 := by
  have o : Orthonormal ℂ (fun n => stepLp (-n)) :=
    orthonormal_stepLp.comp _ neg_injective
  simp_rw [waveCoeff_inner u]
  exact o.sum_inner_products_le (u.toLp a)

/-- **The convolution bound** `|∬ a(x)b(y)G(x+y)| ≤ S‖a‖‖b‖`. -/
theorem convForm_le {a b : SlabWave → ℂ} (ha : Continuous a) (hb : Continuous b) (G : H) {S : ℝ}
    (hS : ∀ n,‖waveBasis.repr G n‖ ≤ S) (u : MemLp a 2 waveLaw) (v : MemLp b 2 waveLaw) :
    ‖convForm ha hb G‖ ≤ S*(‖u.toLp a‖*‖v.toLp b‖) := by
  have S0 : 0 ≤ S := (norm_nonneg _).trans (hS 0)
  have part (F : Finset RelativeStep) :
      ‖∑ n ∈ F,waveBasis.repr G n*(waveCoeff a n*waveCoeff b n)‖ ≤ S*(‖u.toLp a‖*‖v.toLp b‖) := by
    calc _ ≤ ∑ n ∈ F,‖waveBasis.repr G n*(waveCoeff a n*waveCoeff b n)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ F,S*(‖waveCoeff a n‖*‖waveCoeff b n‖) := by
          gcongr with n; rw [norm_mul,norm_mul]; gcongr; exact hS n
      _ = S*∑ n ∈ F,‖waveCoeff a n‖*‖waveCoeff b n‖ := by rw [mul_sum]
      _ ≤ S*(Real.sqrt (∑ n ∈ F,‖waveCoeff a n‖^2)*Real.sqrt (∑ n ∈ F,‖waveCoeff b n‖^2)) := by
          gcongr; exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ ≤ S*(‖u.toLp a‖*‖v.toLp b‖) := by
          gcongr
          · rw [Real.sqrt_le_left (norm_nonneg _)]; exact waveCoeff_bessel u F
          · rw [Real.sqrt_le_left (norm_nonneg _)]; exact waveCoeff_bessel v F
  exact le_of_tendsto' ((continuous_norm.tendsto _).comp (convForm_hasSum ha hb G)) part

end
end SlabHeat3D
