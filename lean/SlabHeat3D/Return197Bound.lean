import SlabHeat3D.Return197Read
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
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "J" => SlabCoord S

variable {k : ℕ}
local notation "P" => Equiv.Perm (Fin (k+3))
local notation "Z" => ((0,0,0) : RelativeStep)
local notation "A" => fun (B : Mat) => energyPositionRow B⁻¹

theorem send_mass197 (b : Bool) (T : (Fin k → J) → S → ℂ) :
    cMass (send197 U b T)≤readingScale ν^2*∑ v,∑ i,‖T v i‖^2 := by
  have h : ‖(rowMatrix192 U 0 b)ᵀ‖≤readingScale ν := by
    rw [transpose_norm192]
    exact row_norm192 p a s le_rfl b
  unfold cMass
  rw [sum_slot_head,sum_comm,mul_sum]
  apply sum_le_sum; intro v _
  have t := array_bound_complex (array192 h) (T v)
  simpa only [send197,slot_head_cons,slot_tail_cons,Matrix.transpose_apply,rowMatrix192,
    Matrix.of_apply,reading_row_zero] using t

theorem third_mass197 (σ : P) (X : ComplexSlots J (k+3)) :
    (∑ v,∑ i,‖triple197 U σ X v i‖^2)≤readingScale ν^2*
      cMass (read193 (rows193 n M Z) U 0 (pair197 σ) (fun _ => false) X) := by
  let T := read193 (rows193 n M Z) U 0 (pair197 σ) (fun _ => false) X
  have h (v : Fin k → J) (i : S) :
      ‖triple197 U σ X v i‖^2≤readingScale ν^2*∑ z,‖T (slotCons z v,i)‖^2 := by
    have t := array_bound_complex (site_analysis p zero_le_one a s false) (fun z => T (slotCons z v,i))
    rw [read_pair197]
    simp only [position_site_row] at t
    refine le_trans ?_ t
    exact single_le_sum (f:=fun j => ‖∑ z,(energyPositionRow U⁻¹ j z:ℂ)*T (slotCons z v,i)‖^2)
      (fun j _ => sq_nonneg _) (mem_univ i)
  refine (sum_le_sum fun v _ => sum_le_sum fun i _ => h v i).trans_eq ?_
  simp only [←mul_sum]
  congr 1
  unfold cMass
  rw [Fintype.sum_prod_type,sum_slot_head,sum_comm (s:=univ (α:=J))]
  exact sum_congr rfl fun _ _ => sum_comm

/-- A third position reading and either physical return cost two
bounded row operators, including when the common site is at a face. -/
theorem third_bound197 (b : Bool) (σ : P) (X : ComplexSlots J (k+3)) :
    layerSize (send197 U b (triple197 U σ X))≤readingScale ν^2*
      size193 (rows193 n M Z) U 0 (pair197 σ) (fun _ => false) X := by
  unfold layerSize size193
  rw [←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply (sq_le_sq₀ (coeff_nonneg _) (mul_nonneg (sq_nonneg _) (coeff_nonneg _))).mp
  rw [c_length_sq,mul_pow,c_length_sq,sq (readingScale ν^2),mul_assoc]
  exact (send_mass197 p a s b _).trans
    (mul_le_mul_of_nonneg_left (third_mass197 p a s σ X) (sq_nonneg _))

end
end SlabHeat3D.EulerSum
