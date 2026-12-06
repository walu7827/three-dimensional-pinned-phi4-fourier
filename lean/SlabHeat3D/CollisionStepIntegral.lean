import SlabHeat3D.HistoryCollision
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


/-- The position integrand of R6 (43) in physical coordinates. -/
def stepForm (ν : ℝ) (p : 0<ν) (ℓ t r x : ℝ) :=
  regularCollisionForm ν p (fun w => zeroCollisionStep ν ℓ x (t-r) (reflectNormal w))
    (zeroCollisionStep ν ℓ x r)

private theorem step_form_eq {ν : ℝ} (p : 0<ν) (ℓ t r x : ℝ) :
    stepForm ν p ℓ t r x=(9*(π:ℂ)/16)*(∫ k,
      historyKernel ν ℓ (x/ℓ) (fun d => hitBy d (t-r)) (fun d => hitBy d r) k
      ∂(regularResonance ν p : Measure FreeWaves)) := by
  unfold stepForm zeroCollisionStep
  simp_rw [face_read_reverse]
  rfl

theorem step_form_measurable {Z : Type} [MeasurableSpace Z] {ν : ℝ} (p : 0<ν)
    (ℓ : ℝ) {t r x : Z → ℝ} (mt : Measurable t) (mr : Measurable r) (mx : Measurable x) :
    Measurable (fun z => stepForm ν p ℓ (t z) (r z) (x z)) := by
  simp_rw [step_form_eq]
  apply measurable_const.mul
  apply measurable_slice
  apply history_kernel_measurable p ℓ ((mx.comp measurable_fst).div measurable_const) measurable_snd
  · exact hit_by_measurable.comp (measurable_snd.prodMk ((mt.sub mr).comp measurable_fst.fst))
  · exact hit_by_measurable.comp (measurable_snd.prodMk (mr.comp measurable_fst.fst))
  · exact fun _ _ => hit_by_bound _ _
  · exact fun _ _ => hit_by_bound _ _

theorem step_form_bound {ν : ℝ} (p : 0<ν) :
    ∃ C : ℝ,∀ ℓ t r x,‖stepForm ν p ℓ t r x‖≤C := by
  obtain ⟨B,b⟩ := history_kernel_bound p
  refine ⟨‖9*(π:ℂ)/16‖*(B*(regularResonance ν p : Measure FreeWaves).real Set.univ),?_⟩
  intro ℓ t r x
  rw [step_form_eq,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact norm_integral_le_of_norm_le_const (Eventually.of_forall
    (b _ _ _ _ (fun _ => hit_by_bound _ _) (fun _ => hit_by_bound _ _)))

private theorem position_measurable {Z : Type} [MeasurableSpace Z] {ν : ℝ} (p : 0<ν)
    (ℓ : ℝ) {t r : Z → ℝ} (mt : Measurable t) (mr : Measurable r) :
    Measurable (fun z => ∫ x in (0:ℝ)..ℓ,stepForm ν p ℓ (t z) (r z) x) :=
  measurable_moving measurable_const measurable_const
    (step_form_measurable p ℓ (mt.comp measurable_fst) (mr.comp measurable_fst) measurable_snd)

theorem step_integrals {ν ℓ t : ℝ} (p : 0<ν) (hl : 0<ℓ) (ht : 0<t) :
    (∀ r,IntervalIntegrable (stepForm ν p ℓ t r) volume 0 ℓ) ∧
    IntervalIntegrable (fun r => ∫ x in (0:ℝ)..ℓ,stepForm ν p ℓ t r x) volume 0 t := by
  obtain ⟨C,b⟩ := step_form_bound p
  constructor
  · intro r
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hl.le).mpr
    exact Integrable.of_bound (step_form_measurable p ℓ (measurable_const (a := t))
      (measurable_const (a := r)) measurable_id).aestronglyMeasurable C
        (Eventually.of_forall (b ℓ t r))
  · apply (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr
    exact Integrable.of_bound (position_measurable p ℓ (measurable_const (a := t))
      measurable_id).aestronglyMeasurable _ (Eventually.of_forall fun r =>
        intervalIntegral.norm_integral_le_of_norm_le_const (fun x _ => b ℓ t r x))

theorem single_collision_measurable {ν : ℝ} (p : 0<ν) (ℓ : ℝ) :
    Measurable (singleCollisionReading ν p ℓ) := by
  apply Measurable.mul
  · fun_prop
  exact measurable_moving measurable_const measurable_id
    (position_measurable p ℓ measurable_fst measurable_snd)

theorem single_collision_bound {ν : ℝ} (p : 0<ν) (ℓ : ℝ) :
    ∃ C : ℝ,∀ t,0<t → ‖singleCollisionReading ν p ℓ t‖≤C := by
  obtain ⟨C,b⟩ := step_form_bound p
  refine ⟨C*|ℓ-0|,?_⟩
  intro t ht
  have h : ‖∫ r in (0:ℝ)..t,∫ x in (0:ℝ)..ℓ,stepForm ν p ℓ t r x‖≤C*|ℓ-0| * |t-0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun r _ =>
      intervalIntegral.norm_integral_le_of_norm_le_const fun x _ => b ℓ t r x
  rw [singleCollisionReading,norm_mul,norm_neg,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
  apply (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr ht.le)).trans_eq
  rw [sub_zero t,abs_of_pos ht,mul_left_comm,inv_mul_cancel₀ ht.ne',mul_one]

end
end SlabHeat3D
