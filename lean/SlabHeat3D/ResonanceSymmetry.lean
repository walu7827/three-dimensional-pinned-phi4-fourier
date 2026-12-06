import SlabHeat3D.PositiveResonance
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

theorem free_change (T : FreeWaves → FreeWaves) (t : Function.Involutive T)
    (m : MeasurePreserving T freeLaw freeLaw) (f : PositionWaves → ℂ) :
    (∫ z,f (z.1,T z.2) ∂positionWaveLaw)=∫ z,f z ∂positionWaveLaw := by
  have a : MeasurePreserving (fun z : PositionWaves => (z.1,T z.2)) positionWaveLaw positionWaveLaw :=
    (MeasurePreserving.id cellLaw).prod m
  have v : Function.Involutive (fun z : PositionWaves => (z.1,T z.2)) := by
    intro z
    simp [t z.2]
  exact a.integral_comp (MeasurableEquiv.ofInvolutive _ v a.measurable).measurableEmbedding f

theorem permuted_broadened (ν ℓ l q η : ℝ) {s r : FourSigns}
    (T : FreeWaves → FreeWaves) (t : Function.Involutive T)
    (m : MeasurePreserving T freeLaw freeLaw) (e : Equiv.Perm (Fin 4))
    (w : ∀ k i,closedWaves (T k) i=closedWaves k (e i)) (b : ∀ i,s i=r (e i)) :
    broadenedTerm ν ℓ l q η s=broadenedTerm ν ℓ l q η r := by
  unfold broadenedTerm
  rw [←free_change T t m]
  apply integral_congr_ae
  filter_upwards with z
  have a : wavePhase ν z.1 (T z.2) s=wavePhase ν z.1 z.2 r := by
    unfold wavePhase
    simp_rw [w,b]
    exact Equiv.sum_comp e (fun i => waveSign (r i)*bareFrequency ν (z.1,closedWaves z.2 i))
  have d : waveDenominator ν z.1 (T z.2)=waveDenominator ν z.1 z.2 := by
    unfold waveDenominator
    simp_rw [w]
    exact Equiv.prod_comp e (fun i => (bareFrequency ν (z.1,closedWaves z.2 i):ℂ)^2)
  have g (c) : slotSum ν ℓ l q z.1 (T z.2) s c=slotSum ν ℓ l q z.1 z.2 r c := by
    unfold slotSum
    simp_rw [w,b]
    exact Equiv.sum_comp e (fun i => signedLeg ν ℓ l q (z.1,closedWaves z.2 i) (r i) c)
  simp only [jointPhase,jointAmplitude,fourAmplitude,a,d,g]

theorem flipped_broadened (ν ℓ l q η : ℝ) (s : FourSigns) :
    broadenedTerm ν ℓ l q η (flipSigns s)=broadenedTerm ν ℓ l q η s := by
  unfold broadenedTerm
  apply integral_congr_ae
  filter_upwards with z
  simp only [jointPhase,flipped_phase,resonanceKernel,neg_sq,jointAmplitude,fourAmplitude,
    flipped_slots,Bool.not_false,Bool.not_true,neg_mul_neg]
  rw [mul_comm (slotSum _ _ _ _ _ _ _ true)]

end
end SlabHeat3D
