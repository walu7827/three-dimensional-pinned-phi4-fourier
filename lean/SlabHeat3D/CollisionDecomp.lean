import SlabHeat3D.CrossWidth
import SlabHeat3D.CollisionPositive

/-! # M3, Proposition pr:gap: `𝒜 = 2λ + compact`

Paper (proof of Proposition pr:gap): "The diagonal terms give the
multiplication operator `2λ`. … Integration and removal of the Poisson
width in norm give a compact operator. Thus `𝒜=m+compact`."
-/

namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
open scoped Real ComplexConjugate InnerProductSpace
local notation "H" => Lp ℂ 2 waveLaw

variable {ν : ℝ}

theorem two_loss_cont (p : 0<ν) : Continuous (fun k => 2*(EulerSum.loss208 ν k:ℂ)) :=
  continuous_const.mul (Complex.continuous_ofReal.comp (EulerSum.loss_cont208 p))

/-- The diagonal multiplier `m=2λ`. -/
def lossMul (p : 0<ν) : H →L[ℂ] H := waveMul (two_loss_cont p)

/-- The form identity on continuous functions. -/
theorem collision_decomp_form (p : 0<ν) {h f : SlabWave → ℂ} (hh : Continuous h) (hf : Continuous f) :
    ⟪(memLp_wave (Complex.continuous_conj.comp hh)).toLp _,bareCollisionOperator ν p ((memLp_wave hf).toLp _)⟫_ℂ=
      ⟪(memLp_wave (Complex.continuous_conj.comp hh)).toLp _,
        (lossMul p+(9/16:ℂ)•crossIntOp p) ((memLp_wave hf).toLp _)⟫_ℂ := by
  set G := (memLp_wave (Complex.continuous_conj.comp hh)).toLp _
  set F := (memLp_wave hf).toLp f
  have conv (X : H) : ⟪G,X⟫_ℂ=∫ k,h k*X k ∂waveLaw := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(memLp_wave (Complex.continuous_conj.comp hh)).coeFn_toLp] with k e
    rw [RCLike.inner_apply,e]; simp [mul_comm]
  rw [ContinuousLinearMap.add_apply,inner_add_right,← cross_collision_operator p hh hf,conv,
    bare_operator_form p (memLp_wave hh) (memLp_wave hf),collision_form_split p hh hf,conv]
  congr 1
  apply integral_congr_ae
  filter_upwards [waveMul_ae (two_loss_cont p) F,(memLp_wave hf).coeFn_toLp] with k e1 e2
  rw [lossMul,e1,e2]

/-- **`𝒜=2λ+compact` (proof of Proposition pr:gap).** -/
theorem collision_decomp (p : 0<ν) : bareCollisionOperator ν p=lossMul p+(9/16:ℂ)•crossIntOp p := by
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
  rw [eG,eF]
  exact collision_decomp_form p hh (stepWave_cont i)

/-- **The compact part.** -/
theorem collision_compact_part (p : 0<ν) : IsCompactOperator ((9/16:ℂ)•crossIntOp p) :=
  by rw [ContinuousLinearMap.coe_smul']; exact (crossIntOp_compact p).smul _

end
end SlabHeat3D
