import SlabHeat3D.BareReverseSigns
import SlabHeat3D.CollisionAmplitudeLimit
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

open Fin.CommRing Matrix ProbabilityTheory
variable {n M : ℕ} [NeZero M] {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν X L : ℝ}
local notation "I" => Site n M
local notation "V" => slabVolume n M
local notation "Fn" => PacketPoint → ℂ
local notation "Side" => PacketPoint → Bool → ℂ

def bareWidth (ν X : ℝ) (h f : Fn) (η : ℝ) (s : FourSigns) :=
  ∫ k,(resonanceKernel η (wavePhase ν X k s):ℂ)*bareAmplitude ν X h f s k ∂freeLaw

theorem bare_width_flip (ν X : ℝ) (h f : Fn) (η : ℝ) (s : FourSigns) :
    bareWidth ν X h f η (flipSigns s)=bareWidth ν X h f η s := by
  unfold bareWidth
  rw [←bare_free_change _ neg_neg bare_free_neg]
  simp only [bare_reverse_phase,bare_reverse_amplitude,resonanceKernel,neg_sq]

theorem bare_width_permute (ν X : ℝ) (h f : Fn) (η : ℝ) {s r : FourSigns}
    (T : FreeWaves → FreeWaves) (t : Function.Involutive T)
    (m : MeasurePreserving T freeLaw freeLaw) (e : Equiv.Perm (Fin 4))
    (w : ∀ k i,closedWaves (T k) i=closedWaves k (e i)) (b : ∀ i,s i=r (e i)) :
    bareWidth ν X h f η s=bareWidth ν X h f η r := by
  unfold bareWidth
  rw [←bare_free_change T t m]
  apply integral_congr_ae
  filter_upwards with k
  have a : wavePhase ν X (T k) s=wavePhase ν X k r := by
    unfold wavePhase
    simp_rw [w,b]
    exact Equiv.sum_comp e (fun i => waveSign (r i)*bareFrequency ν (X,closedWaves k i))
  have d : waveDenominator ν X (T k)=waveDenominator ν X k := by
    unfold waveDenominator
    simp_rw [w]
    exact Equiv.prod_comp e (fun i => (bareFrequency ν (X,closedWaves k i):ℂ)^2)
  have g (v) : bareSlotSum ν X v (T k) s=bareSlotSum ν X v k r := by
    unfold bareSlotSum
    simp_rw [w,b]
    exact Equiv.sum_comp e (fun i => bareSignedLeg ν v (X,closedWaves k i) (r i))
  simp only [bareAmplitude,a,d,g]

end
end SlabHeat3D
