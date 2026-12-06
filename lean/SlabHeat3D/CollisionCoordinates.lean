import SlabHeat3D.SixResonances
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

/-- R1 momentum convention for the prescribed q₃. -/
def collisionWaves (k : FreeWaves) : Fin 4 → SlabWave :=
  ![k.1,k.2.1,k.2.2,k.1+k.2.1-k.2.2]

def collisionPhase (ν : ℝ) (k : FreeWaves) :=
  ∑ i,waveSign (collisionSigns i)*bareFrequency ν (0,collisionWaves k i)

def collisionDifference (ν : ℝ) (f : SlabWave → ℂ) (k : FreeWaves) :=
  ∑ i,(waveSign (collisionSigns i):ℂ)*bareFrequency ν (0,collisionWaves k i)*f (collisionWaves k i)

def collisionAmplitude (ν ℓ l q X : ℝ) (k : FreeWaves) :=
  collisionDifference ν (fun w => faceImpactSymbol ν ℓ l q (X,w) true) k*
    collisionDifference ν (fun w => faceImpactSymbol ν ℓ l q (X,w) false) k/
    (∏ i,(bareFrequency ν (0,collisionWaves k i):ℂ)^2)

def invertThird (k : FreeWaves) : FreeWaves := (k.1,k.2.1,-k.2.2)

theorem invert_third_law : MeasurePreserving invertThird freeLaw freeLaw :=
  (MeasurePreserving.id waveLaw).prod ((MeasurePreserving.id waveLaw).prod reverse_wave_law)

private theorem alignment (k : FreeWaves) (i : Fin 4) :
    closedWaves (invertThird k) i=
      if collisionSigns i then collisionWaves k i else -collisionWaves k i := by
  fin_cases i <;> simp [closedWaves,invertThird,collisionSigns,collisionWaves,lastWave]
  abel

private theorem aligned_frequency (ν X : ℝ) (k : FreeWaves) (i : Fin 4) :
    bareFrequency ν (X,closedWaves (invertThird k) i)=bareFrequency ν (0,collisionWaves k i) := by
  rw [alignment]
  split
  · rfl
  · exact reverse_frequency ν (0,collisionWaves k i)

private theorem aligned_slot (ν ℓ l q X : ℝ) (k : FreeWaves) (b : Bool) :
    slotSum ν ℓ l q X (invertThird k) collisionSigns b=
    collisionDifference ν (fun w => faceImpactSymbol ν ℓ l q (X,w) (!b)) k := by
  apply sum_congr rfl
  intro i _
  rw [signedLeg,aligned_frequency,alignment]
  have e (s) : faceImpactSymbol ν ℓ l q (X,-collisionWaves k i) s=
      faceImpactSymbol ν ℓ l q (X,collisionWaves k i) (!s) :=
    reverse_impact ν ℓ l q (X,collisionWaves k i) s
  cases b <;> cases h : collisionSigns i <;> simp [e]

theorem aligned_phase (ν X : ℝ) (k : FreeWaves) :
    wavePhase ν X (invertThird k) collisionSigns=collisionPhase ν k := by
  simp only [wavePhase,collisionPhase,aligned_frequency]

theorem aligned_amplitude (ν ℓ l q X : ℝ) (k : FreeWaves) :
    fourAmplitude ν ℓ l q X (invertThird k) collisionSigns=collisionAmplitude ν ℓ l q X k := by
  simp only [fourAmplitude,aligned_slot,waveDenominator,aligned_frequency,collisionAmplitude,
    Bool.not_false,Bool.not_true]

end
end SlabHeat3D
