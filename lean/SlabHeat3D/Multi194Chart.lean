import SlabHeat3D.Multi194Near
import SlabHeat3D.Multi194Schur
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Filter
open scoped Matrix Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
variable {α : Type*} [DecidableEq α]

variable {l d : ℕ}
local notation "X" => ComplexSlots J l
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s

local notation "Mat" => Matrix I I ℝ
local notation "H" => shortChart U
local notation "C" => forwardCost ν 1
open Fin.CommRing

def chartAction194 (B : Mat) (K : X) (x : Fin l → J) :=
  ∑ y,(tensorEntry (chartEntry B) x y:ℂ)*K y

theorem chart_size194 (K : X) : layerSize (chartAction194 U K)≤C^l*layerSize K := by
  have cp := zero_le_one.trans (forward_cost_one (ν:=ν) (show (0:ℝ)≤1 from zero_le_one))
  unfold layerSize
  rw [←mul_div_assoc]
  exact div_le_div_of_nonneg_right (coeff_of_square (x:=chartAction194 U K) (y:=K)
    (pow_nonneg cp _) (array_bound_complex (physical_chart_tensor p zero_le_one a s l).1 K))
    (Real.sqrt_nonneg _)

local notation "test" => fun (e : MarkLayout l d) (u : RelativeStep) (b c : Bool) (K : X) =>
  test194 e (pick194 H b) (pick194 H c) (Equiv.refl _) (shift192 n M u) K

/-- Keep the two selected rows in the separated reading. All other
legs are changed together, with no dependence on the board size. -/
theorem chart_trace194 (e : MarkLayout l d) (u : RelativeStep) (b c : Bool) (K : X) :
    cLength (trace194 e u b c (chartAction194 U K))≤C^d*cLength (test e u b c K) := by
  have cp := zero_le_one.trans (forward_cost_one (ν:=ν) (show (0:ℝ)≤1 from zero_le_one))
  have eq (i : I) (w : Fin d → J) :
      trace194 e u b c (chartAction194 U K) (w,i)=
        chartAction194 U (fun v => test e u b c K (v,i)) w := by
    rw [trace194,chartAction194,sum_marks e,sum_comm]
    unfold chartAction194
    refine sum_congr rfl fun v _ => ?_
    rw [sum_two_coordinates]
    simp only [tensor_marks,show ∀ x y : Fin 2 → J,tensorEntry (chartEntry U) x y=
      chartEntry U (x 0) (y 0)*chartEntry U (x 1) (y 1) by
        intro x y; exact Fin.prod_univ_two _,test194,pick194,short_chart_entry,
      coord194,Equiv.refl_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Complex.ofReal_mul,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  apply coeff_of_square (pow_nonneg cp _)
  unfold cMass
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,sum_comm,
    sum_comm (s:=univ (α:=Fin d → J)),mul_sum]
  refine sum_le_sum fun i _ => ?_
  simp_rw [eq]
  exact array_bound_complex (physical_chart_tensor p zero_le_one a s d).1
    (fun v => test e u b c K (v,i))

end
end SlabHeat3D.EulerSum
