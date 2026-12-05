import SlabHeat3D.JointFourAmplitude
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

/-- A single amplitude majorant works for all positions and clocks.
Only the record factors are discontinuous and each has norm at most 1/2. -/
theorem joint_amplitude_bound {ν : ℝ} (p : 0<ν) :
    ∃ K : ℝ,∀ (ℓ l q : ℝ) (s : FourSigns) (z : PositionWaves),
      ‖jointAmplitude ν ℓ l q s z‖≤K := by
  let w := fun k : FreeWaves => ∑ i,‖(bareFrequency ν (0,closedWaves k i):ℂ)‖
  have c : Continuous w := continuous_finset_sum _ fun i _ =>
    (Complex.continuous_ofReal.comp (closed_frequency_cont ν 0 i)).norm
  obtain ⟨K,h⟩ := isCompact_univ.exists_bound_of_continuousOn
    (((c.mul c).mul (inverse_denominator_cont p 0).norm).continuousOn)
  refine ⟨K,?_⟩
  intro ℓ l q s z
  have a (b : Bool) : ‖slotSum ν ℓ l q z.1 z.2 s b‖≤w z.2 := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    rw [signedLeg,norm_mul,norm_mul]
    have e : ‖(waveSign (s i):ℂ)‖=1 := by cases s i <;> simp [waveSign]
    rw [e,one_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) ((face_impact_bound p ℓ l q _ _).trans
      (by norm_num))
  have d := h z.2 trivial
  refine le_trans ?_ ((le_abs_self _).trans d)
  rw [jointAmplitude,fourAmplitude,div_eq_mul_inv,norm_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (a false) (a true) (norm_nonneg _) ((norm_nonneg _).trans (a false))) (norm_nonneg _)

theorem joint_amplitude_integrable {ν : ℝ} (p : 0<ν) (ℓ l q : ℝ) (s : FourSigns) :
    Integrable (jointAmplitude ν ℓ l q s) positionWaveLaw := by
  obtain ⟨K,h⟩ := joint_amplitude_bound p
  exact Integrable.of_bound (joint_amplitude_measurable p ℓ l q s) K
    (Eventually.of_forall (h ℓ l q s))

end
end SlabHeat3D
