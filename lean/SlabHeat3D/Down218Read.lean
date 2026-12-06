import SlabHeat3D.Down218Time
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
open scoped ContDiff
variable {n M k l : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "Mat" => Matrix I I ℝ
local notation "X" => ComplexSlots J (k+1)
local notation "Y" => ComplexSlots J (k+3)
variable {B : ℝ}
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "W" => hartreeEnergyRoot n M p zero_le_one a s

/-- The positive coefficient descent of R22 (195), before multiplying by ε.
Momentum is sent back after the third position reading. -/
def down218 (U : Mat) (k : ℕ) : Y →L[ℝ] X :=
  (((mult197 k) • return197 U true (Equiv.refl _)).toContinuousLinearMap).restrictScalars ℝ

theorem down_eq218 (U : Mat) (x : symmetricTensors J (k+3)) :
    down218 U k x.val=(leadingReturn U⁻¹ x).val := by
  rw [leading195]
  rfl

def downCost218 (ν : ℝ) (k : ℕ) := ‖mult197 k‖*readingScale ν^2

theorem down_read218 {D : ℝ} {x : Y} (q : reads215 W 0 x D) :
    Real.sqrt n*layerSize (down218 W k x)≤downCost218 ν k*D := by
  let σ := Equiv.refl (Fin (k+3))
  change Real.sqrt n*layerSize (mult197 k • symSlots (send197 W true (triple197 W σ x)))≤_
  rw [smul_layer_size]
  have h := (sym_layer_size _).trans (third_bound197 p a s true σ x)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (norm_nonneg _))
    (Real.sqrt_nonneg _)).trans ?_
  unfold downCost218
  rw [←mul_assoc ‖mult197 k‖,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (q _ _ _) (by positivity)

end
end SlabHeat3D.EulerSum
