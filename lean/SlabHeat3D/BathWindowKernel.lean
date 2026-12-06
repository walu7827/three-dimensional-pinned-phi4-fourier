import SlabHeat3D.ReflectedBathGreen
namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1200000
local notation "W(" x ")" => Measure.restrict (volume : Measure ℝ) (Ioc 0 x)
local notation "ρ" => Measure.prod cellLaw waveLaw
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
variable {ν ℓ T : ℝ}

variable {α δ B : ℝ}
local notation "Y(" a "," d "," b "," l ")" => Measure.restrict (volume : Measure ℝ) (Ioc (a*d*l) (a*b*l))

def bathWindowKernel (p : 0<ν) (ℓ α : ℝ) (h : ParityTimeSpace T) (b y : ℝ) :=
  (-(ℓ:ℂ))*responsePair (faceWeightIntegrand p ℓ α b y) (h b)

private theorem term_meas (p : 0<ν) (ℓ α : ℝ) :
    StronglyMeasurable (Function.uncurry (faceWeightIntegrand p ℓ α)) := by
  have w : Measurable (fun q : ℝ × ℝ => ((q.2*Real.exp (-q.2)/(q.2/α):ℝ):ℂ)) := by fun_prop
  exact StronglyMeasurable.ite (measurableSet_le measurable_fst (measurable_snd.div_const α))
    (w.stronglyMeasurable.smul ((face_drive_meas p ℓ).comp_measurable
      ((measurable_snd.div_const α).sub measurable_fst))) stronglyMeasurable_const

private theorem term_bound (p : 0<ν) (ℓ : ℝ) (ha : 0<α) (b : ℝ) {y : ℝ} (hy : 0<y) :
    ‖faceWeightIntegrand p ℓ α b y‖ ≤ α*(‖jointCollision p‖*(1/2)) := by
  unfold faceWeightIntegrand
  dsimp only
  split
  · rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,
      show y*Real.exp (-y)/(y/α)=α*Real.exp (-y) by field_simp,abs_of_pos (by positivity)]
    exact mul_le_mul (mul_le_of_le_one_right ha.le (Real.exp_le_one_iff.mpr (by linarith)))
      (face_drive_bound p ℓ _) (norm_nonneg _) ha.le
  · rw [norm_zero]
    positivity

theorem bath_window_kernel_integrable (p : 0<ν) (hl : 0<ℓ) (ha : 0<α) (hd : 0<δ)
    (B : ℝ) (h : ParityTimeSpace T) :
    Integrable (Function.uncurry (bathWindowKernel p ℓ α h)) (Measure.prod W(T) Y(α,δ,B,ℓ)) := by
  have u := (slabParity.subtypeL.continuous.comp_stronglyMeasurable
    (Lp.stronglyMeasurable h)).comp_measurable (show Measurable (fun q : ℝ × ℝ => q.1)
      from measurable_fst)
  have m := response_pair_cont.comp_stronglyMeasurable ((term_meas p ℓ α).prodMk u)
  let C := α*(‖jointCollision p‖*(1/2))
  have i := ((Lp.memLp h).integrable (by norm_num)).norm
  have v : Integrable (fun _ : ℝ => (1:ℝ)) Y(α,δ,B,ℓ) := integrable_const _
  apply ((i.const_mul (‖-(ℓ:ℂ)‖*C)).mul_prod v).mono'
    (m.aestronglyMeasurable.const_mul _)
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)]
    with q hy
  change ‖bathWindowKernel p ℓ α h q.1 q.2‖≤‖-(ℓ:ℂ)‖*C*‖h q.1‖*1
  rw [bathWindowKernel,norm_mul,mul_one,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((response_pair_bound _ _).trans
    (mul_le_mul_of_nonneg_right (term_bound p ℓ ha _ ((mul_pos (mul_pos ha hd) hl).trans hy.1))
      (norm_nonneg _))) (norm_nonneg _)

theorem bath_window_kernel_pair (p : 0<ν) (hl : 0<ℓ) (ha : 0<α) (hd : 0<δ)
    (hB : δ≤B) (h : ParityTimeSpace T) (b : ℝ) :
    responsePair (faceWeight p ℓ α δ B b) (h b)=
      ∫ y,bathWindowKernel p ℓ α h b y ∂Y(α,δ,B,ℓ) := by
  have flip (f g : H) : responsePair f g=responsePair g f := by
    unfold responsePair
    simp only [mul_comm]
  unfold bathWindowKernel
  rw [face_weight_formula p hl ha hd hB,response_pair_smul,integral_const_mul,flip,
    response_pair_dual,←ContinuousLinearMap.integral_comp_comm _
      (face_weight_integrable p hl ha hd hB b)]
  apply congrArg ((-(ℓ:ℂ))*·)
  apply integral_congr_ae
  exact ae_of_all _ fun y => (response_pair_dual _ _).symm.trans (flip _ _)

end
end SlabHeat3D
