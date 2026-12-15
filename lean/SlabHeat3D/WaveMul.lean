import SlabHeat3D.CrossOperator
import Mathlib.MeasureTheory.Function.Holder

/-! # Multiplication by a continuous weight on `L²(waveLaw)`

Paper (proof of Proposition pr:gap): "Up to bounded multipliers and
reflections …". The weights `w_i` and phases are continuous on the
compact torus, so multiplication by them is bounded on `L²`.
-/

namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
open scoped Real ComplexConjugate InnerProductSpace ENNReal
local notation "H" => Lp ℂ 2 waveLaw

theorem memLp_top_cont {g : SlabWave → ℂ} (hg : Continuous g) : MemLp g ∞ waveLaw := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  exact memLp_top_of_bound hg.aestronglyMeasurable C (Eventually.of_forall fun x => hC x (mem_univ x))

/-- Multiplication by a continuous weight. -/
def waveMul {g : SlabWave → ℂ} (hg : Continuous g) : H →L[ℂ] H :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL waveLaw ∞ 2 2 ((memLp_top_cont hg).toLp g)

theorem waveMul_ae {g : SlabWave → ℂ} (hg : Continuous g) (f : H) :
    (waveMul hg f : SlabWave → ℂ) =ᵐ[waveLaw] fun x => g x*f x := by
  unfold waveMul
  rw [ContinuousLinearMap.holderL_apply_apply]
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r:=2) ((memLp_top_cont hg).toLp g) f,
    (memLp_top_cont hg).coeFn_toLp] with x e1 e2
  rw [e1,ContinuousLinearMap.mul_apply',e2]

/-- The fixed-time cross operator `α·M_Ĝ R(β·)` with `G=φ⋆ψ`. -/
def crossOp {α β φ ψ : SlabWave → ℂ} (hα : Continuous α) (hβ : Continuous β)
    (hφ : Continuous φ) (hψ : Continuous ψ) : H →L[ℂ] H :=
  (waveMul hα).comp ((waveMult (repr_le_norm ((memLp_wave (wconv_cont hφ hψ)).toLp _))).comp
    (waveReflect.comp (waveMul hβ)))

/-- **The fixed-time cross operator is compact.** -/
theorem crossOp_compact {α β φ ψ : SlabWave → ℂ} (hα : Continuous α) (hβ : Continuous β)
    (hφ : Continuous φ) (hψ : Continuous ψ) : IsCompactOperator (crossOp hα hβ hφ hψ) := by
  unfold crossOp
  rw [ContinuousLinearMap.coe_comp',ContinuousLinearMap.coe_comp']
  exact ((conv_multiplier_compact _).comp_clm _).clm_comp _

/-- **The fixed-time cross term is the form of `crossOp`.** -/
theorem crossOp_form {α β φ ψ : SlabWave → ℂ} (hα : Continuous α) (hβ : Continuous β)
    (hφ : Continuous φ) (hψ : Continuous ψ) {h f : SlabWave → ℂ} (hh : Continuous h) (hf : Continuous f) :
    ∫ k,(α k.1*h k.1)*(β k.2.1*f k.2.1)*φ k.2.2*ψ (k.1+k.2.1-k.2.2) ∂freeLaw=
      ⟪(memLp_wave (Complex.continuous_conj.comp hh)).toLp _,crossOp hα hβ hφ hψ ((memLp_wave hf).toLp _)⟫_ℂ := by
  have e := cross_conv (hα.mul hh) (hβ.mul hf) hφ hψ
  simp only [Pi.mul_apply] at e
  rw [e,convForm_operator]
  have eb : (memLp_wave (hβ.mul hf)).toLp _=waveMul hβ ((memLp_wave hf).toLp f) := by
    apply Lp.ext
    filter_upwards [(memLp_wave (hβ.mul hf)).coeFn_toLp,waveMul_ae hβ ((memLp_wave hf).toLp f),
      (memLp_wave hf).coeFn_toLp] with x e1 e2 e3
    rw [e1,e2,e3]; rfl
  rw [eb]
  set Y := waveMult (repr_le_norm ((memLp_wave (wconv_cont hφ hψ)).toLp _))
    (waveReflect (waveMul hβ ((memLp_wave hf).toLp f)))
  change _=⟪_,waveMul hα Y⟫_ℂ
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(memLp_wave (Complex.continuous_conj.comp (hα.mul hh))).coeFn_toLp,
    (memLp_wave (Complex.continuous_conj.comp hh)).coeFn_toLp,waveMul_ae hα Y] with x e1 e2 e3
  rw [RCLike.inner_apply,RCLike.inner_apply,e1,e2,e3]
  simp only [Function.comp_apply,Pi.mul_apply,map_mul,Complex.conj_conj]
  ring

end
end SlabHeat3D
