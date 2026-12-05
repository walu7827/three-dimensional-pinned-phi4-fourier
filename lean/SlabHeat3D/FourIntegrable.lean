import SlabHeat3D.FourWaveRegularity
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
local notation "Fn" => PacketPoint → ℂ

private def controlled (f : FreeWaves → ℂ) : Prop :=
  AEStronglyMeasurable f freeLaw ∧ ∃ K : ℝ,∀ k,‖f k‖≤K

private theorem smooth_bound {f : FreeWaves → ℂ} (h : Continuous f) : controlled f := by
  obtain ⟨K,b⟩ := isCompact_univ.exists_bound_of_continuousOn h.continuousOn
  exact ⟨h.aestronglyMeasurable,K,fun k => b k trivial⟩

private theorem pair_bound {f g : FreeWaves → ℂ} (a : controlled f) (b : controlled g) :
    controlled (fun k => f k*g k) := by
  obtain ⟨m,C,u⟩ := a
  obtain ⟨n,D,v⟩ := b
  refine ⟨m.mul n,C*D,fun k => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (u k) (v k) (norm_nonneg _) ((norm_nonneg _).trans (u k))

private theorem slot_bound {ν : ℝ} (p : 0<ν) (ℓ l q X : ℝ) (s : FourSigns) (b : Bool) :
    controlled (fun k => slotSum ν ℓ l q X k s b) := by
  let f := fun i k => signedLeg ν ℓ l q (X,closedWaves k i) (s i) b
  have a (i) : controlled (f i) := by
    unfold f signedLeg
    apply pair_bound
    · exact smooth_bound (continuous_const.mul
        (Complex.continuous_ofReal.comp (closed_frequency_cont ν X i)))
    · exact ⟨closed_impact_measurable p ℓ l q X i _,1/2,
        fun k => face_impact_bound p ℓ l q _ _⟩
  choose K h using fun i => (a i).2
  exact ⟨aestronglyMeasurable_fun_sum _ (fun i _ => (a i).1),∑ i,K i,
    fun k => (norm_sum_le _ _).trans (sum_le_sum fun i _ => h i k)⟩

theorem four_phase_integrable {ν : ℝ} (p : 0<ν) (u ℓ l q X : ℝ) (s : FourSigns) :
    Integrable (fourPhaseTerm ν u ℓ l q X s) freeLaw := by
  have e : controlled (fourPhaseTerm ν u ℓ l q X s) := by
    unfold fourPhaseTerm fourAmplitude
    simp only [div_eq_mul_inv]
    apply pair_bound
    · exact smooth_bound (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp (wave_phase_cont ν X s))))
    · exact pair_bound (pair_bound (slot_bound p ℓ l q X s false)
        (slot_bound p ℓ l q X s true)) (smooth_bound (inverse_denominator_cont p X))
  obtain ⟨m,K,h⟩ := e
  exact Integrable.of_bound m K (Eventually.of_forall h)

end
end SlabHeat3D
