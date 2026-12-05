import SlabHeat3D.BareRayTail
import SlabHeat3D.FourLegFormula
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

def bareSignedLeg (ν : ℝ) (g : Fn) (x : PacketPoint) (s : Bool) :=
  (waveSign s:ℂ)*bareFrequency ν x*branchAmplitude g x s

def bareSlotRow (ν : ℝ) (g : Fn) (a : Bool) : Side :=
  if a then bareInitialSide g else barePositionSide ν 0

def bareMovingRow (ν : ℝ) (f : Fn) (t : ℝ) (a : Bool) : Side :=
  if a then bareWorkSide ν f t else barePositionSide ν t

theorem bare_wave_twice (x : PacketPoint) : reverseWave (reverseWave x)=x := by
  simp [reverseWave]

theorem bare_amplitude_flip (g : Fn) (x : PacketPoint) (s : Bool) :
    branchAmplitude g (reverseWave x) (!s)=branchAmplitude g x s := by
  cases s <;> simp [branchAmplitude,reverseWave]

theorem bare_moving_row (p : 0<ν) (f : Fn) (t : ℝ) (a : Bool) (x : PacketPoint) (j : Bool) :
    bareMovingRow ν f t a x j=
      ∑ i,bareSlotRow ν f a x i*barePolarFlow ν t x i j := by
  cases a
  · simp only [bareMovingRow,bareSlotRow,Bool.false_eq_true,if_false,bare_position_zero_row p,
      ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
    simp [barePositionSide,bare_position_polar p,inverseScale]
  · simp only [bareMovingRow,bareSlotRow,if_true,bareWorkSide,Matrix.mul_apply,
      Matrix.neg_apply,bare_flow_polar p,bareInitialSide]

/-- Each work row contains the minus sign of B. On the moving side the
momentum component of e_s contributes -iσ, on the initial side its
conjugate contributes +iσ. -/
theorem bare_slot_read (p : 0<ν) (f : Fn) (x : PacketPoint) (s a : Bool) :
    (∑ i,bareSlotRow ν f a x i*energyPolar s i)=displacementRead (bareFrequency ν x)*
      (if a then Complex.I*bareSignedLeg ν f x s else 1) := by
  cases a
  · simp [bareSlotRow,bare_position_zero_row p,energyPolar,displacementRead,div_eq_mul_inv]
  · have w := Complex.ofReal_ne_zero.mpr (bare_frequency_pos p x).ne'
    simp only [bareSlotRow,if_true,bareInitialSide,branchMatrix,neg_mul,Finset.sum_neg_distrib,
      polar_symbol_action,bareSignedLeg]
    cases s <;> simp [displacementRead,energyPolar,waveSign] <;> field_simp

theorem bare_slot_conj (p : 0<ν) (h : Fn) (x : PacketPoint) (s a : Bool) :
    (∑ i,bareSlotRow ν h a (reverseWave x) i*conj (energyPolar s i))=
      displacementRead (bareFrequency ν x)*(if a then -Complex.I*bareSignedLeg ν h x s else 1) := by
  have e (i) : conj (energyPolar s i)=energyPolar (!s) i := by
    cases i <;> cases s <;> simp [energyPolar]
  have v : waveSign (!s)= -waveSign s := by cases s <;> simp [waveSign]
  simp only [e,bare_slot_read p,bareSignedLeg,bare_amplitude_flip,reverse_frequency,v,Complex.ofReal_neg]
  cases a <;> simp

end
end SlabHeat3D
