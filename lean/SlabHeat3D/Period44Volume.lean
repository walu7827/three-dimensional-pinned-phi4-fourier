import SlabHeat3D.Static44Expansion
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
open PacketTopology ProbabilityTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192

variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M

local notation "Vol" => slabVolume n M

/-- An operator error on the position block costs the same amount in
HS divided by the square root of the physical volume. -/
theorem period44_volume (A : S → S → ℂ) :
    (Real.sqrt Vol)⁻¹*rowHS A≤‖energyOp A‖ := by
  have f : ReturnFrame A ‖energyOp A‖ := by
    intro z
    simpa only [mul_comm] using energy_op_action A z
  have c : (Fintype.card S:ℝ)=Vol := by simp [Site,slabVolume,area,pow_two]
  rw [inv_mul_le_iff₀ (Real.sqrt_pos_of_pos slab_volume_pos)]
  apply (sq_le_sq₀ (row_hs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [row_hs_sq,mul_pow,Real.sq_sqrt slab_volume_pos.le,sum_comm]
  calc
    _ ≤ ∑ _ : S,‖energyOp A‖^2 := sum_le_sum fun j _ => by
      have h := pow_le_pow_left₀ (coeff_nonneg _) (return_frame_column f j) 2
      rw [c_length_sq] at h
      exact h
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul,c]

theorem period44_triangle (A B D : S → S → ℂ) :
    rowGap Vol A D≤rowGap Vol A B+rowGap Vol B D := by
  unfold rowGap
  rw [←mul_add,←sub_add_sub_cancel A B D]
  exact mul_le_mul_of_nonneg_left (row_hs_add _ _) (by positivity)

/-- R14 §4 takes the diagonal after the full matrix comparison. -/
theorem period44_diagonal (A B : S → S → ℂ) :
    (Real.sqrt Vol)⁻¹*cLength (fun i => A i i-B i i)≤rowGap Vol A B := by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (sq_le_sq₀ (coeff_nonneg _) (row_hs_nonneg _)).mp
  rw [c_length_sq,row_hs_sq]
  exact sum_le_sum fun i _ => single_le_sum (f:=fun j => ‖(A-B) i j‖^2)
    (fun _ _ => sq_nonneg _) (mem_univ i)

end
end SlabHeat3D.EulerSum
