import SlabHeat3D.SlotContinuity
import SlabHeat3D.LinearDuhamel
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory

abbrev SlotLevel (n M k i : ℕ) := ComplexSlots (SlabCoord (Site n M)) (2*(k+i)+4)

variable {n M k : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "E" => SlotLevel n M k

/-- Solve the triangular system directly in energy tensor coordinates. -/
def slotDrive (A : Matrix I I ℝ) (ε : ℝ) (D : ∀ i, E i →L[ℝ] E i) (f : ℝ → E 0) : ∀ i, ℝ → E i
  | 0 => f
  | i+1 => fun t => ((n:ℝ)*ε) • complexRaise A
      (linearConvolution (D i) (slotDrive A ε D f i) t)

def slotState (A : Matrix I I ℝ) (ε : ℝ) (D : ∀ i, E i →L[ℝ] E i) (f : ℝ → E 0) (i : ℕ) : ℝ → E i :=
  linearConvolution (D i) (slotDrive A ε D f i)

theorem slot_drive_cont (A : Matrix I I ℝ) (ε : ℝ) (D : ∀ i, E i →L[ℝ] E i) (f : ℝ → E 0)
    (hf : Continuous f) (i : ℕ) : Continuous (slotDrive A ε D f i) := by
  induction i with
  | zero => exact hf
  | succ i ih =>
    have c : Continuous (linearConvolution (D i) (slotDrive A ε D f i)) :=
      continuous_iff_continuousAt.mpr (fun t => (propagated_derivative _ _ ih t).continuousAt)
    exact ((complex_raise_continuous (d:=2*(k+i)+3) A).comp c).const_smul ((n:ℝ)*ε)

theorem slot_state_derivative (A : Matrix I I ℝ) (ε : ℝ) (D : ∀ i, E i →L[ℝ] E i) (f : ℝ → E 0)
    (hf : Continuous f) (i : ℕ) (t : ℝ) :
    HasDerivAt (slotState A ε D f i)
      (D i (slotState A ε D f i t)+slotDrive A ε D f i t) t :=
  propagated_derivative _ _ (slot_drive_cont A ε D f hf i) t

theorem slot_state_cont (A : Matrix I I ℝ) (ε : ℝ) (D : ∀ i, E i →L[ℝ] E i) (f : ℝ → E 0)
    (hf : Continuous f) (i : ℕ) : Continuous (slotState A ε D f i) :=
  continuous_iff_continuousAt.mpr (fun t => (slot_state_derivative A ε D f hf i t).continuousAt)

theorem slot_state_initial (A : Matrix I I ℝ) (ε : ℝ) (D : ∀ i, E i →L[ℝ] E i) (f : ℝ → E 0) (i : ℕ) : slotState A ε D f i 0=0 := by
  simp [slotState,linearConvolution]

theorem slot_drive_next (A : Matrix I I ℝ) (ε : ℝ) (D : ∀ i, E i →L[ℝ] E i) (f : ℝ → E 0) (i : ℕ) (t : ℝ) :
    slotDrive A ε D f (i+1) t=((n:ℝ)*ε) • complexRaise A (slotState A ε D f i t) := rfl

end
end SlabHeat3D
