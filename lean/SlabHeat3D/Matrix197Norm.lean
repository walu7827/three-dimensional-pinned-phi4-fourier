import SlabHeat3D.Matrix197Physical
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {n M k : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "Mat" => Matrix S S ℝ

open Matrix
open scoped Matrix.Norms.L2Operator
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "H" => hartreeEnergyRoot n M p zero_le_one a s

private theorem cube_sum197 (v : S → ℝ) {D F : ℝ} (hd : 0≤D)
    (h : ∀ i,|v i|≤D) (u : legMass v≤F) :
    (∑ i,|v i^3|)≤D*F := by
  apply le_trans _ (mul_le_mul_of_nonneg_left u hd)
  rw [legMass,mul_sum]
  apply sum_le_sum; intro i _
  rw [pow_succ,abs_mul,abs_of_nonneg (sq_nonneg _),mul_comm]
  exact mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)

/-- The entrywise cube has both absolute row and absolute column
sums bounded using one dispersive factor and two square-sum factors. -/
theorem kernel_norm197 {t : ℝ} (ht : 0≤t) (b : Bool) :
    ‖kernel197 H t b‖≤(readingScale ν)^2*(1/ν^2)^2*positionMaximum H H⁻¹ t := by
  let L : Mat := fun i j => positionReading H H⁻¹ t i j ^ 3
  let D := positionMaximum H H⁻¹ t
  have dp : 0≤D := position_maximum_nonneg _ _ _
  have q := physical_position_row_column (n:=n) (M:=M) p zero_le_one a s ht
  have h : ‖L‖≤D*(1/ν^2)^2 := by
    apply op192 (mul_nonneg dp (sq_nonneg _))
    exact absolute_rows_operator L (mul_nonneg dp (sq_nonneg _))
      (fun i => cube_sum197 _ dp (position_reading_le_maximum _ _ _ i) (q i).1)
      (fun j => cube_sum197 _ dp (fun i => position_reading_le_maximum _ _ _ i j) (q j).2)
  have eq : kernel197 H t b=(rowMatrix192 H 0 b)ᵀ*(L*rowMatrix192 H 0 true) := by
    ext x y
    simp only [kernel_entry197,mul_apply,transpose_apply,rowMatrix192,reading_row_zero,
      mul_sum,mul_assoc,L]
  rw [eq]
  refine (l2_opNorm_mul _ _).trans ?_
  rw [transpose_norm192]
  have cp := (reading_scale_pos ν).le
  refine (mul_le_mul (row_norm192 p a s le_rfl b)
    ((l2_opNorm_mul _ _).trans (mul_le_mul h (row_norm192 p a s le_rfl true)
      (norm_nonneg _) (mul_nonneg dp (sq_nonneg _)))) (norm_nonneg _) cp).trans_eq ?_
  unfold D
  ring

end
end SlabHeat3D.EulerSum
