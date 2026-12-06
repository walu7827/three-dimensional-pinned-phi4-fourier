import SlabHeat3D.Read192Previous
import SlabHeat3D.Read192Box
namespace SlabHeat3D.EulerSum
open Finset Set Matrix Filter NormedSpace
open scoped Matrix Topology Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "Mat" => Matrix S S ℝ
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "J" => SlabCoord S

local notation "Rows" => Matrix S J ℝ

private theorem restricted192 (B : Mat) (T : J → ℂ) (i : S) (R : ℕ) (b : Bool) :
    (∑ j,‖if slabSteps i j≤R then physicalSlice192 B T b j else 0‖^2)≤
      ∑ v ∈ box192 R,‖physicalSlice192 B T b (shift192 n M v i)‖^2 := by
  apply box_sum192 R i _ (fun j => ‖physicalSlice192 B T b j‖^2) (fun _ => sq_nonneg _)
  · intro j h; rw [if_pos h]
  · intro j h; simp [not_le.mpr h]

/-- First delete the entries on which the finite row is zero. Its full
operator bound then pays for the contraction with no factor of the volume. -/
theorem old_box192 (B : Mat) (T : J → ℂ) {R : ℕ} {D : ℝ} {L : Rows}
    (loc : near192 id site192 R L) (bound : ‖L‖≤D) (i : S) :
    ‖∑ y,(oldRow192 B L i y:ℂ)*T y‖^2≤
      D^2*(∑ v ∈ box192 R,∑ b,‖physicalSlice192 B T b (shift192 n M v i)‖^2) := by
  let g : J → ℂ := Sum.elim (physicalSlice192 B T false) (physicalSlice192 B T true)
  let w := fun x : J => if slabSteps i (site192 x)≤R then g x else 0
  have eq : (∑ y,(oldRow192 B L i y:ℂ)*T y)=∑ x,(L i x:ℂ)*w x := by
    have a (x : J) : (L i x:ℂ)*w x=(L i x:ℂ)*g x := by
      unfold w
      split
      · rfl
      · rename_i h
        simp [loc i x (lt_of_not_ge h)]
    simp_rw [a]
    rw [Fintype.sum_sum_type (f:=fun x => (L i x:ℂ)*g x)]
    simp only [old_row_expand192,Complex.ofReal_add,Complex.ofReal_sum,Complex.ofReal_mul,
      add_mul,sum_add_distrib,sum_mul,g,Sum.elim_inl,Sum.elim_inr,physicalSlice192,mul_sum,mul_assoc]
    congr 1 <;> exact sum_comm
  rw [eq]
  have h := array_bound_complex (array192 bound) w
  refine ((single_le_sum (f:=fun j => ‖∑ x,(L j x:ℂ)*w x‖^2)
    (fun _ _ => sq_nonneg _) (mem_univ i)).trans h).trans ?_
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [Fintype.sum_sum_type,sum_comm (s:=box192 R),Fintype.sum_bool,add_comm]
  exact add_le_add (restricted192 B T i R true) (restricted192 B T i R false)

end
end SlabHeat3D.EulerSum
