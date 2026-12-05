import SlabHeat3D.HistoryKernelOverlap
import SlabHeat3D.HistoryFubini
import SlabHeat3D.ClockRemoveShort
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


/-- R6 §5 after exchanging the regular measure, the position average
and the common clock. The forward slot sees the time left in the record. -/
theorem history_collision {ν ℓ t : ℝ} (p : 0<ν) (hl : 0≤ℓ) (ht : 0<t) :
    frequencyMean (clockCollision ν p ℓ) t=
      -((t:ℂ)⁻¹*(∫ r in Set.Icc 0 t,∫ X in (0:ℝ)..1,regularCollisionForm ν p
        (fun w => faceRead ν ℓ X w true (fun u => hitBy u (t-r)))
        (fun w => faceRead ν ℓ X w false (fun u => hitBy u r)))) := by
  letI := record_probability zero_lt_one
  have f := history_swap p ℓ (recordFrequency 1)
    (history_phase_measurable t) (history_phase_measurable t)
    (fun _ _ => (port_phase_unit _ _).le) (fun _ _ => (port_phase_unit _ _).le)
  have g := history_swap p ℓ (volume.restrict (Set.Icc 0 t))
    (history_hit_measurable (measurable_const.sub measurable_id : Measurable (fun r => t-r)))
    (history_hit_measurable (measurable_id : Measurable (fun r : ℝ => r)))
    (fun _ _ => hit_by_bound _ _) (fun _ _ => hit_by_bound _ _)
  simp only [id_eq] at g
  simp_rw [face_read_phase] at f
  unfold frequencyMean clockCollision
  rw [integral_neg,f,g,mul_left_comm (t:ℂ)⁻¹,←integral_const_mul (t:ℂ)⁻¹]
  congr 2
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with X hx
  rw [←integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun k =>
    history_kernel_overlap p ⟨le_of_lt hx.1,hx.2⟩ hl ht k)

/-- R6 (43), in the characteristic representation of R1 (11).
Both time arguments and the physical position x are unscaled here. -/
def singleCollisionReading (ν : ℝ) (p : 0<ν) (ℓ t : ℝ) :=
  -((t:ℂ)⁻¹)*(∫ r in (0:ℝ)..t,∫ x in (0:ℝ)..ℓ,regularCollisionForm ν p
    (fun w => zeroCollisionStep ν ℓ x (t-r) (reflectNormal w))
    (zeroCollisionStep ν ℓ x r))

theorem clock_collision_reading {ν ℓ t : ℝ} (p : 0<ν) (hl : 0<ℓ) (ht : 0<t) :
    (ℓ:ℂ)*frequencyMean (clockCollision ν p ℓ) t=singleCollisionReading ν p ℓ t := by
  let Q := fun r x => regularCollisionForm ν p
    (fun w => zeroCollisionStep ν ℓ x (t-r) (reflectNormal w)) (zeroCollisionStep ν ℓ x r)
  have pos (r) :
      (∫ x in (0:ℝ)..ℓ,Q r x)=(ℓ:ℂ)*(∫ X in (0:ℝ)..1,regularCollisionForm ν p
        (fun w => faceRead ν ℓ X w true (fun u => hitBy u (t-r)))
        (fun w => faceRead ν ℓ X w false (fun u => hitBy u r))) := by
    have e := intervalIntegral.integral_comp_mul_left (a := (0:ℝ)) (b := 1) (Q r) hl.ne'
    rw [mul_zero,mul_one,Complex.real_smul,Complex.ofReal_inv] at e
    have v : (∫ x in (0:ℝ)..ℓ,Q r x)=(ℓ:ℂ)*(∫ X in (0:ℝ)..1,Q r (ℓ*X)) := by
      rw [e,←mul_assoc,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hl.ne'),one_mul]
    rw [v]
    unfold Q zeroCollisionStep
    simp only [mul_div_cancel_left₀ _ hl.ne',face_read_reverse]
  rw [history_collision p hl.le ht,integral_Icc_eq_integral_Ioc]
  change _ = -((t:ℂ)⁻¹)*(∫ r in (0:ℝ)..t,∫ x in (0:ℝ)..ℓ,Q r x)
  simp_rw [intervalIntegral.integral_of_le ht.le,pos,integral_const_mul]
  ring

end
end SlabHeat3D
