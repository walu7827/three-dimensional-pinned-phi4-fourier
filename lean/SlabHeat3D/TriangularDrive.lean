import SlabHeat3D.LinearDuhamel
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory

variable {s : ℕ → ℕ}
local notation "E" => (fun i => Fin (s i) → ℂ)
variable (D : ∀ i, (Fin (s i) → ℂ) →L[ℝ] (Fin (s i) → ℂ))
  (U : ∀ i, (Fin (s i) → ℂ) →L[ℂ] (Fin (s (i+1)) → ℂ)) (f : ℝ → Fin (s 0) → ℂ)

/-- At each level only the preceding level is needed. No infinite sum is taken. -/
def triangularDrive : ∀ i, ℝ → E i
  | 0 => f
  | i+1 => fun t => U i (linearConvolution (D i) (triangularDrive i) t)

def triangularState (i : ℕ) : ℝ → E i :=
  linearConvolution (D i) (triangularDrive D U f i)

theorem triangular_drive_cont (hf : Continuous f) (i : ℕ) : Continuous (triangularDrive D U f i) := by
  induction i with
  | zero => exact hf
  | succ i ih =>
    have c : Continuous (linearConvolution (D i) (triangularDrive D U f i)) :=
      continuous_iff_continuousAt.mpr (fun t => (propagated_derivative _ _ ih t).continuousAt)
    exact (U i).continuous.comp c

theorem triangular_derivative (hf : Continuous f) (i : ℕ) (t : ℝ) :
    HasDerivAt (triangularState D U f i)
      (D i (triangularState D U f i t)+triangularDrive D U f i t) t :=
  propagated_derivative _ _ (triangular_drive_cont D U f hf i) t

theorem triangular_cont (hf : Continuous f) (i : ℕ) : Continuous (triangularState D U f i) :=
  continuous_iff_continuousAt.mpr (fun t => (triangular_derivative D U f hf i t).continuousAt)

theorem triangular_initial (i : ℕ) : triangularState D U f i 0=0 := by
  simp [triangularState,linearConvolution]

theorem triangular_next (i : ℕ) (t : ℝ) :
    triangularDrive D U f (i+1) t=U i (triangularState D U f i t) := rfl

end
end SlabHeat3D
