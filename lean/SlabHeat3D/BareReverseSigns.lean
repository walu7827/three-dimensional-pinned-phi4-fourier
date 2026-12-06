import SlabHeat3D.BareSignedAverage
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

theorem bare_reverse_frequency (ν X : ℝ) (k : SlabWave) :
    bareFrequency ν (X,-k)=bareFrequency ν (X,k) :=
  reverse_frequency ν (X,k)

theorem bare_reverse_phase (ν X : ℝ) (k : FreeWaves) (s : FourSigns) :
    wavePhase ν X (-k) (flipSigns s)= -wavePhase ν X k s := by
  rw [flipped_phase]
  simp only [wavePhase,bare_closed_neg,bare_reverse_frequency]

theorem bare_reverse_sum (ν X : ℝ) (g : Fn) (k : FreeWaves) (s : FourSigns) :
    bareSlotSum ν X g (-k) (flipSigns s)= -bareSlotSum ν X g k s := by
  unfold bareSlotSum
  rw [←sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  rw [bare_closed_neg]
  have e (w : SlabWave) : (X,-w)=reverseWave (X,w) := rfl
  change bareSignedLeg _ _ _ (!(s i))=_
  have a : waveSign (!(s i))= -waveSign (s i) := by cases s i <;> simp [waveSign]
  simp only [bareSignedLeg,e,bare_amplitude_flip,reverse_frequency,a,Complex.ofReal_neg,neg_mul]

theorem bare_reverse_amplitude (ν X : ℝ) (h f : Fn) (k : FreeWaves) (s : FourSigns) :
    bareAmplitude ν X h f (flipSigns s) (-k)=bareAmplitude ν X h f s k := by
  simp only [bareAmplitude,bare_reverse_sum,neg_mul,mul_neg,neg_neg,waveDenominator,
    bare_closed_neg,bare_reverse_frequency]

/-- Both waves and polarizations must be reversed. The product is
unchanged for complex bilinear tests, while the frequency changes sign. -/
theorem bare_cos_pair (ν t X : ℝ) (h f : Fn) (s : FourSigns) (k : FreeWaves) :
    bareCosTerm ν t X h f s k=
      (barePhaseTerm ν t X h f s k+barePhaseTerm ν t X h f (flipSigns s) (-k))/2 := by
  rw [bareCosTerm,barePhaseTerm,barePhaseTerm,bare_reverse_amplitude,bare_reverse_phase,
    Complex.ofReal_cos,Complex.cos,Complex.ofReal_mul,Complex.ofReal_neg]
  have e₁ (a b : ℂ) : -Complex.I*a*b= -(a*b)*Complex.I := by ring
  have e₂ (a b : ℂ) : -Complex.I*a*(-b)=a*b*Complex.I := by ring
  rw [e₂,e₁]
  ring

end
end SlabHeat3D
