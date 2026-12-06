import SlabHeat3D.Local203Integral
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {n M : ℕ} [NeZero M] {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "J" => SlabCoord (Site n M)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
open Matrix
local notation "I" => Site n M
local notation "K" => physicalHartree n M p zero_le_one a s
local notation "C" => hartreeProfile n M p zero_le_one a s
local notation "L" => cubeGreen44 K⁻¹

def rows203 (A : Mat) : Matrix I J ℝ := energyPositionRow A
local notation "Q" => rows203 U⁻¹
local notation "F" => rows203 U

theorem green_rows203 : K⁻¹ * F=Q := by
  have q : K⁻¹*U=U⁻¹ := by
    rw [←physical_energy_root_square,Matrix.mul_inv_rev,Matrix.mul_assoc,
      (physical_energy_root_inverse p zero_le_one a s).1,mul_one]
  ext i j
  cases j with
  | inl j => exact congrArg (fun A : Mat => A i j) q
  | inr j => simp [Matrix.mul_apply,rows203,energyPositionRow]

theorem row_bounds203 : ‖Q‖≤readingScale ν ∧ ‖F‖≤forwardCost ν 1 := by
  constructor
  · have e : Q=rowMatrix192 U 0 false := by
      ext i j
      simp [rowMatrix192,reading_row_zero,position_site_row,rows203]
    rw [e]
    exact row_norm192 p a s le_rfl false
  · apply op192 (zero_le_one.trans (forward_cost_one zero_le_one))
    intro x
    have y : legMass (fun i => x (.inl i))≤legMass x := by
      unfold legMass
      rw [Fintype.sum_sum_type (f:=fun j => x j^2)]
      exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)
    have b := (forward_root_bound p zero_le_one a s (fun i => x (.inl i))).trans
      (mul_le_mul_of_nonneg_left y (sq_nonneg _))
    simpa only [rows203,energyPositionRow,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
      zero_mul,sum_const_zero,add_zero,legMass,mulVec,dotProduct] using b

/-- The sign comes from C a_i = -b_i. This is K_q with a position
output and a momentum input. -/
theorem drift_rows203 : (Qᵀ*(L*Q))*(energyDriftMatrix U)ᵀ= -kernel197 U 0 false := by
  have e : Q*(energyDriftMatrix U)ᵀ= -rowMatrix192 U 0 true := by
    ext i j
    simp only [Matrix.mul_apply,transpose_apply,neg_apply,rowMatrix192,reading_row_zero]
    have v := congrFun (drift_position_sign p zero_le_one a s i) j
    rw [position_site_row] at v
    simpa only [mulVec,dotProduct,Pi.neg_apply,mul_comm,rows203] using v
  have r (i j : I) : positionReading U U⁻¹ 0 i j=K⁻¹ i j := by
    have g : K⁻¹=U⁻¹*U⁻¹ᵀ := by
      rw [(physical_energy_root_inverse p zero_le_one a s).2.2,
        ←physical_energy_root_square,Matrix.mul_inv_rev]
    rw [g]
    simp [positionReading,oneCoefficientFlow,energyPositionRow,dotProduct,
      Fintype.sum_sum_type,Matrix.mul_apply]
  rw [Matrix.mul_assoc,Matrix.mul_assoc,e,Matrix.mul_neg,Matrix.mul_neg]
  congr 1
  ext i j
  simp only [kernel_entry197,r,Matrix.mul_apply,transpose_apply,rowMatrix192,reading_row_zero,
    position_site_row,rows203,cubeGreen44,of_apply,mul_sum,mul_assoc]

end
end SlabHeat3D.EulerSum
