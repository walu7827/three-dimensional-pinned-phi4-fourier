import SlabHeat3D.WaveMultiplier
import SlabHeat3D.WaveConvolutionCross

/-! # The convolution form as a reflected Fourier multiplier

Paper (proof of Proposition pr:gap): "a convolution in a signed sum of the
two tested wave vectors. Up to bounded multipliers and reflections …"

`∬ a(x)b(y)G(x+y) = ⟪ā, M_Ĝ R b⟫` with `R b = b(-·)` and `M_Ĝ` the
Fourier multiplier with symbol `Ĝ`.
-/

namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
open scoped Real ComplexConjugate InnerProductSpace Topology
local notation "H" => Lp ℂ 2 waveLaw

theorem wave_neg_preserving : MeasurePreserving (fun x : SlabWave => -x) waveLaw waveLaw :=
  Measure.measurePreserving_neg waveLaw

theorem stepWave_arg_neg (m : RelativeStep) (x : SlabWave) : stepWave m (-x)=conj (stepWave m x) := by
  simp only [stepWave,Prod.fst_neg,Prod.snd_neg,map_mul,fourier_apply,smul_neg,fourier_neg']

/-- The reflection `b ↦ b(-·)`. -/
def waveReflect : H →L[ℂ] H :=
  (Lp.compMeasurePreservingₗᵢ ℂ (fun x : SlabWave => -x) wave_neg_preserving).toContinuousLinearMap

theorem waveReflect_repr (b : H) (n : RelativeStep) :
    waveBasis.repr (waveReflect b) n=waveBasis.repr b (-n) := by
  rw [waveBasis_repr,waveBasis_repr]
  have h := Lp.coeFn_compMeasurePreserving b wave_neg_preserving
  rw [integral_congr_ae (g:=fun x => b (-x)*conj (stepWave n x))]
  · have := integral_neg_eq_self (μ:=waveLaw) (fun x => b x*conj (stepWave (-n) x))
    rw [← this]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [stepWave_arg_neg,stepWave_neg,Complex.conj_conj]
  · filter_upwards [h] with x e
    rw [show waveReflect b=Lp.compMeasurePreserving (fun x : SlabWave => -x) wave_neg_preserving b from rfl,e]
    rfl

theorem repr_le_norm (G : H) (n : RelativeStep) : ‖waveBasis.repr G n‖ ≤ ‖G‖ := by
  rw [← LinearIsometryEquiv.norm_map waveBasis.repr G]
  exact lp.norm_apply_le_norm (by norm_num) _ n

theorem repr_conj_coeff {a : SlabWave → ℂ} (ha : Continuous a) (n : RelativeStep) :
    conj (waveBasis.repr ((memLp_wave (Complex.continuous_conj.comp ha)).toLp _) n)=waveCoeff a n := by
  rw [waveBasis_repr,← integral_conj]
  unfold waveCoeff
  apply integral_congr_ae
  filter_upwards [(memLp_wave (Complex.continuous_conj.comp ha)).coeFn_toLp] with k e
  rw [e]; simp

theorem repr_neg_coeff {b : SlabWave → ℂ} (hb : Continuous b) (n : RelativeStep) :
    waveBasis.repr ((memLp_wave hb).toLp _) (-n)=waveCoeff b n := by
  rw [waveCoeff_inner (memLp_wave hb),waveBasis.repr_apply_apply,coe_waveBasis]

/-- **The convolution form as a reflected multiplier.** -/
theorem convForm_operator {a b : SlabWave → ℂ} (ha : Continuous a) (hb : Continuous b) (G : H) :
    convForm ha hb G=⟪(memLp_wave (Complex.continuous_conj.comp ha)).toLp _,
      waveMult (repr_le_norm G) (waveReflect ((memLp_wave hb).toLp _))⟫_ℂ := by
  refine (convForm_hasSum ha hb G).unique ?_
  convert wave_parseval _ _ using 1
  funext n
  rw [waveMult_repr,waveReflect_repr,repr_conj_coeff ha,repr_neg_coeff hb]
  ring

theorem repr_tendsto_zero (G : H) : Tendsto (fun n => waveBasis.repr G n) cofinite (𝓝 0) := by
  have h := (l2_summable (waveBasis.repr G)).tendsto_cofinite_zero
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have := h.sqrt
  simpa [Real.sqrt_sq (norm_nonneg _)] using this

/-- **Every convolution with an `L²` kernel is compact** (the fixed-time kernel step). -/
theorem conv_multiplier_compact (G : H) : IsCompactOperator (waveMult (repr_le_norm G)) :=
  waveMult_compact _ (repr_tendsto_zero G)

end
end SlabHeat3D
