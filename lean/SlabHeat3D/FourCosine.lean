import SlabHeat3D.FourPolarProduct
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
local notation "Fn" => PacketPoint → ℂ

def flipSigns : FourSigns ≃ FourSigns where
  toFun s i := !(s i)
  invFun s i := !(s i)
  left_inv s := by funext i; simp
  right_inv s := by funext i; simp

theorem flipped_phase (ν X : ℝ) (k : FreeWaves) (s : FourSigns) :
    wavePhase ν X k (flipSigns s)= -wavePhase ν X k s := by
  unfold wavePhase
  rw [←sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  change waveSign (!(s i))*_=_
  cases s i <;> simp [waveSign]

theorem flipped_slots (ν ℓ l q X : ℝ) (k : FreeWaves) (s : FourSigns) (b : Bool) :
    slotSum ν ℓ l q X k (flipSigns s) b= -slotSum ν ℓ l q X k s (!b) := by
  unfold slotSum
  rw [←sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  change signedLeg _ _ _ _ _ (!(s i)) b=_
  cases b <;> cases s i <;> simp [signedLeg,waveSign]

def fourCosTerm (ν u ℓ l q X : ℝ) (s : FourSigns) (k : FreeWaves) :=
  (Real.cos (u*wavePhase ν X k s):ℂ)*fourAmplitude ν ℓ l q X k s

/-- The simultaneous sign flip exchanges the signed slots. Their
product is unchanged, even for complex record amplitudes. -/
theorem four_cos_pair (ν u ℓ l q X : ℝ) (s : FourSigns) (k : FreeWaves) :
    fourCosTerm ν u ℓ l q X s k=
    (fourPhaseTerm ν u ℓ l q X s k+fourPhaseTerm ν u ℓ l q X (flipSigns s) k)/2 := by
  have e : fourAmplitude ν ℓ l q X k (flipSigns s)=fourAmplitude ν ℓ l q X k s := by
    simp only [fourAmplitude,flipped_slots,Bool.not_false,Bool.not_true]
    ring
  rw [fourCosTerm,fourPhaseTerm,fourPhaseTerm,e,flipped_phase,Complex.ofReal_cos,Complex.cos,
    Complex.ofReal_mul,Complex.ofReal_neg]
  have e₁ (a b : ℂ) : -Complex.I*a*b= -(a*b)*Complex.I := by ring
  have e₂ (a b : ℂ) : -Complex.I*a*(-b)=a*b*Complex.I := by ring
  rw [e₂,e₁]
  ring

theorem four_cos_sum (ν u ℓ l q X : ℝ) (k : FreeWaves) :
    (∑ s,fourPhaseTerm ν u ℓ l q X s k)=∑ s,fourCosTerm ν u ℓ l q X s k := by
  simp_rw [four_cos_pair]
  rw [←Finset.sum_div,sum_add_distrib,flipSigns.sum_comp (fun s => fourPhaseTerm ν u ℓ l q X s k)]
  ring

end
end SlabHeat3D
