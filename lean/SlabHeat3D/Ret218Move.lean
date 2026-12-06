import SlabHeat3D.Harm219Equation
import SlabHeat3D.Birth215Start
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
variable {n M k : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "G" => Matrix J J ℝ
local notation "X" => ComplexSlots J (k+1)

open private propagated_size215 from SlabHeat3D.Birth215Start
open private exp_op215 from SlabHeat3D.Birth215Flow

/-- On a fixed time window the extra matrix acts for microscopic
duration ε²t. Differentiate its entire tensor power in that parameter. -/
theorem extra_move218 (D : G) {L u b : ℝ} (lp : 0≤L) (op : ‖D‖≤L)
    (up : 0≤u) (short : u≤1) (x : X) (size : layerSize x≤b) :
    layerSize (tensor214 (NormedSpace.exp (u • D)) x-x)≤
      (((k+1:ℕ):ℝ)*(L*(Real.exp L^(k+1)*b)))*u := by
  let y := fun t : ℝ => tensor214 (NormedSpace.exp (t • D)) x
  have der (t : ℝ) : HasDerivAt (fun r => pack204 (y r)) (pack204 (grade214 D k (y t))) t :=
    pack204.hasFDerivAt.comp_hasDerivAt t (tensor_derivative214 D x t)
  have v (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      ‖pack204 (grade214 D k (y t))‖≤((k+1:ℕ):ℝ)*(L*(Real.exp L^(k+1)*b)) := by
    have h : ‖NormedSpace.exp (t • D)‖≤Real.exp L := by
      refine (exp_op215 _).trans (Real.exp_le_exp.mpr ?_)
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans op
    rw [pack_norm204]
    exact (slots_size219 D (y t)).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul op ((propagated_size215 _ x (Real.exp_pos _).le h).trans
        (mul_le_mul_of_nonneg_left size (by positivity))) (layer_size_nonneg _) lp) (by positivity))
  have q := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (der t).hasDerivWithinAt) v (left_mem_Icc.mpr zero_le_one) (show u ∈ Set.Icc 0 1 from ⟨up,short⟩)
  simpa only [y,tensor_zero214,←map_sub,pack_norm204,sub_zero,Real.norm_of_nonneg up] using q

end
end SlabHeat3D.EulerSum
