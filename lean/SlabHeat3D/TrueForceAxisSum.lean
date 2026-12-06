import SlabHeat3D.TrueForceVariance
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

open Fin.CommRing Matrix ProbabilityTheory
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M

local notation "J" => SlabCoord (Site n M)

private theorem axis_rows (D : I → J → ℝ) :
    (∑ a : J,∑ b : J,(∑ i,(forceAxis a).1 i*D i b)^2)=∑ i,∑ b,D i b^2 := by
  rw [Fintype.sum_sum_type]
  simp [forceAxis,momentumDirection,Pi.single_apply,ite_mul]

private theorem axis_square (i : I) : (∑ a : J,(forceAxis a).1 i^2)=1 := by
  rw [Fintype.sum_sum_type]
  simp [forceAxis,momentumDirection,Pi.single_apply,ite_pow]

/-- Sum the three terms of the R8 Hessian over both coordinate directions.
The transpose term has the same square sum as the original one. -/
theorem force_axis_sum (d t : I → ℝ) (b : I → J → ℝ) :
    (∑ j : J,∑ k : J,(∑ i,
      (d i*(forceAxis j).1 i*(forceAxis k).1 i+
       t i*(forceAxis j).1 i*b i k+t i*(forceAxis k).1 i*b i j))^2)≤
      3*∑ i,(d i^2+2*t i^2*∑ j,b i j^2) := by
  let D := fun i (k : J) => d i*(forceAxis k).1 i
  let B := fun i k => t i*b i k
  let a := fun (j k : J) => ∑ i,(forceAxis j).1 i*D i k
  let u := fun (j k : J) => ∑ i,(forceAxis j).1 i*B i k
  have h (x y z : ℝ) : (x+y+z)^2≤3*(x^2+y^2+z^2) := by
    nlinarith [sq_nonneg (x-y),sq_nonneg (y-z),sq_nonneg (x-z)]
  refine le_trans (b:=∑ j,∑ k,3*(a j k^2+u j k^2+u k j^2))
    (sum_le_sum fun j _ => sum_le_sum fun k _ => ?_) ?_
  · refine le_trans (le_of_eq ?_) (h _ _ _)
    congr 1
    unfold a u D B
    rw [←sum_add_distrib,←sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  simp only [←mul_sum,sum_add_distrib]
  rw [sum_comm (f:=fun j k => u k j^2)]
  unfold a u
  rw [axis_rows D,axis_rows B]
  simp only [D,B,mul_pow,←mul_sum,axis_square,mul_one]
  simp_rw [mul_assoc (2:ℝ),←mul_sum]
  exact le_of_eq (by ring)

end
end SlabHeat3D
