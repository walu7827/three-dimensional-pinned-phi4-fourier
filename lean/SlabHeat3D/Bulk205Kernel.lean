import SlabHeat3D.Bulk205Flow
import SlabHeat3D.Bulk205Rotation
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

variable {n M k : ℕ} [NeZero M] {ν : ℝ} (p : 0<ν)
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "Mat" => Matrix I I ℝ
local notation "G" => Matrix J J ℝ
local notation "V" => bareRoot ν n M

def line205 (A : Mat) (E : G) : Mat :=
  let F : Matrix I J ℝ := siteReadingRow A false
  F*E*Fᵀ

def kernel205 (A : Mat) (E : G) (b : Bool) : G :=
  let F : Matrix I J ℝ := siteReadingRow A b
  let T : Matrix I J ℝ := siteReadingRow A true
  let Z := line205 A E
  Fᵀ*(Z ⊙ Z ⊙ Z)*T

def periodicKernel205 (ν t : ℝ) (b : Bool) : G :=
  kernel205 (bareRoot ν n M)⁻¹ (bareRotation ν t)ᵀ b

def periodicReturn205 (ν t : ℝ) : G := periodicKernel205 ν t true*bareRotation ν t

theorem line_entry205 (A : Mat) (t : ℝ) (i j : I) :
    line205 A⁻¹ (propMatrix192 A t) i j=positionReading A A⁻¹ t i j := by
  unfold line205
  rw [Matrix.mul_assoc,Matrix.mul_apply]
  unfold positionReading dotProduct
  apply sum_congr rfl
  intro k _
  rw [Matrix.mul_apply]
  simp only [transpose_apply,position_site_row,propMatrix192,coefficient_entry_apply]

theorem kernel_eq205 (A : Mat) (t : ℝ) (b : Bool) :
    kernel197 A t b=kernel205 A⁻¹ (propMatrix192 A t) b := by
  ext i j
  rw [kernel_entry197]
  unfold kernel205
  rw [Matrix.mul_assoc,Matrix.mul_apply]
  apply sum_congr rfl
  intro v _
  rw [Matrix.mul_apply,mul_sum]
  apply sum_congr rfl
  intro w _
  simp only [transpose_apply,hadamard_apply,line_entry205]
  ring

include p in
theorem rotation_cont205 : Continuous (fun t => (bareRotation ν t : G)) := by
  have c : Continuous (fun t => (bareRotation ν t : G)ᵀ) :=
    continuous_iff_continuousAt.mpr fun t => (rotation_deriv205 p t).continuousAt
  simpa using c.matrix_transpose

include p in
theorem periodic_cont205 : Continuous (fun t => (periodicReturn205 ν t : G)) := by
  have c := rotation_cont205 (n:=n) (M:=M) p
  have h : Continuous (fun t => line205 (V)⁻¹ (bareRotation ν t)ᵀ) :=
    by unfold line205; exact (continuous_const.matrix_mul c.matrix_transpose).matrix_mul continuous_const
  unfold periodicReturn205 periodicKernel205 kernel205
  dsimp only
  apply Continuous.mul _ c
  apply Continuous.matrix_mul _ continuous_const
  apply Continuous.matrix_mul continuous_const
  apply continuous_matrix
  intro i j
  have w := h.matrix_elem i j
  exact (w.mul w).mul w

end
end SlabHeat3D.EulerSum
