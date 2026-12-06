import SlabHeat3D.HistoryKernel
import SlabHeat3D.HistoryOverlap
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


theorem history_phase_measurable (t : ℝ) :
    Measurable (Function.uncurry (fun l u => portPhase (l/t) u)) := by
  unfold Function.uncurry portPhase
  fun_prop

theorem history_hit_measurable {r : ℝ → ℝ} (m : Measurable r) :
    Measurable (Function.uncurry (fun x u => hitBy u (r x))) :=
  hit_by_measurable.comp (measurable_snd.prodMk (m.comp measurable_fst))

private theorem leg_tests {ν : ℝ} (p : 0<ν) (ℓ X t : ℝ) (k : FreeWaves)
    (s : Bool) (r : ℝ → ℝ) (m : Measurable r) (i : Fin 4) :
    let a := legFactor ν k i
    let w := collisionWaves k i
    let f := fun l => a*faceRead ν ℓ X w s (portPhase (l/t))
    let g := fun x => a*faceRead ν ℓ X w s (fun u => hitBy u (r x))
    Measurable f ∧ Measurable g ∧ (∀ x,‖f x‖≤‖a‖) ∧ (∀ x,‖g x‖≤‖a‖) := by
  intro a w f g
  have b (l u : ℝ) := (port_phase_unit (l/t) u).le
  refine ⟨measurable_const.mul (face_read_measurable p ℓ measurable_const measurable_const s
      (history_phase_measurable t) b),
    measurable_const.mul (face_read_measurable p ℓ measurable_const measurable_const s
      (history_hit_measurable m) (fun _ _ => hit_by_bound _ _)),?_,?_⟩
  · intro x
    rw [show f x=a*faceRead ν ℓ X w s (portPhase (x/t)) from rfl,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) ((face_read_bound p ℓ X w s (b x)).trans (by norm_num))
  · intro x
    unfold g
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _)
      ((face_read_bound p ℓ X w s (fun u => hit_by_bound u (r x))).trans (by norm_num))

/-- All cross terms of the two signed differences use one clock.
The product is bilinear, so neither the second phase nor its sign is conjugated. -/
theorem history_kernel_overlap {ν X ℓ t : ℝ} (p : 0<ν) (hx : X ∈ Set.Icc (0:ℝ) 1)
    (hl : 0≤ℓ) (ht : 0<t) (k : FreeWaves) :
    (∫ l,historyKernel ν ℓ X (portPhase (l/t)) (portPhase (l/t)) k ∂recordFrequency 1)=
    (t:ℂ)⁻¹*(∫ r in Set.Icc 0 t,
      historyKernel ν ℓ X (fun u => hitBy u (t-r)) (fun u => hitBy u r) k) := by
  have h := exchange_clock_pair (t := t)
    (hasSum_fintype (fun i => ‖legFactor ν k i‖)).summable
    (hasSum_fintype (fun i => ‖legFactor ν k i‖)).summable
    (leg_tests p ℓ X t k true (fun r => t-r) (measurable_const.sub measurable_id))
    (leg_tests p ℓ X t k false id measurable_id)
    (fun i j => weighted_clock_pair (history_overlap p hx hl ht
      (collisionWaves k i) (collisionWaves k j)) _ _)
  simp only [tsum_fintype,id_eq] at h
  unfold historyKernel
  rw [integral_div,integral_div,←mul_div_assoc]
  exact congrArg (· / historyDenominator ν k) h

end
end SlabHeat3D
