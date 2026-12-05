import SlabHeat3D.ShortRowProduct
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

theorem row_gap_add {V e f : ℝ} {A B C D : X → Y → ℂ}
    (a : rowGap V A B≤e) (b : rowGap V C D≤f) :
    rowGap V (fun i j => A i j+C i j) (fun i j => B i j+D i j)≤e+f := by
  change rowGap V (A+C) (B+D)≤_
  rw [rowGap,add_sub_add_comm]
  exact (mul_le_mul_of_nonneg_left (row_hs_add _ _) (by positivity :
    0≤(Real.sqrt V)⁻¹)).trans (by rw [mul_add]; exact add_le_add a b)

theorem row_gap_scale {V e : ℝ} {A B : X → Y → ℂ} (a : rowGap V A B≤e) (z : ℂ) :
    rowGap V (fun i j => z*A i j) (fun i j => z*B i j)≤‖z‖*e := by
  simp only [rowGap,rowHS,Pi.sub_apply,←mul_sub,length_mul]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left a (norm_nonneg _)

omit [Fintype Y] in
theorem row_sandwich_eq (H : X → X → ℂ) (P R : X → Y → ℂ) :
    returnSandwich H P R=
      rowJoin (rowJoin (fun a i => P i a) (fun j i => H i j)) (fun b j => R j b) := by
  funext a b
  simp only [returnSandwich,cPair,rowJoin,sum_mul]
  rw [sum_comm]

theorem row_symmetric_gap {V K L D e f g : ℝ}
    {H H' : X → X → ℂ} {P P' R R' : X → Y → ℂ}
    (h : RowHSApprox V H H' D g) (p : RowHSApprox V P P' K e) (r : RowHSApprox V R R' L f) :
    rowGap V (returnSymmetric H P R) (returnSymmetric H' P' R')≤
      2*(L*(D*e+K*g)+K*D*f) := by
  have a := row_approx_join (row_approx_join (row_approx_flip p) (row_approx_flip h))
    (row_approx_flip r)
  unfold returnSymmetric
  rw [row_sandwich_eq,row_sandwich_eq,two_mul]
  exact row_gap_add a.gap (row_approx_flip a).gap

end
end SlabHeat3D
