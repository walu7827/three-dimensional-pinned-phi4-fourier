import SlabHeat3D.Local203Ward
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {n M k : ℕ} [NeZero M] {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "J" => SlabCoord (Site n M)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
local notation "X" => ComplexSlots J (k+1)
local notation "G" => Matrix J J ℝ
open Matrix
local notation "K" => physicalHartree n M p zero_le_one a s
local notation "Q" => rows203 U⁻¹
local notation "F" => rows203 U
local notation "T" => residual203 p a s (n:=n) (M:=M)
local notation "L" => cubeGreen44 K⁻¹

def staticCost203 (ν : ℝ) :=
  readingScale ν*(staticCost44 ν*forwardCost ν 1)*driftCost ν 1

theorem static_pos203 (ν : ℝ) : 0≤staticCost203 ν :=
  mul_nonneg (mul_nonneg (reading_scale_pos _).le (mul_nonneg (abs_nonneg _)
    (zero_le_one.trans (forward_cost_one zero_le_one)))) (zero_le_one.trans (drift_cost_one zero_le_one))

/-- R23 before (203). Both estimates are in operator norm. -/
theorem static_matrix203 (hp : 0<ε) :
    ‖star194 U ν ε-(6:ℝ) • (Qᵀ*(L*Q))‖≤
      readingScale ν*(ε*staticCost44 ν*forwardCost ν 1) ∧
    ‖-(star194 U ν ε*(energyDriftMatrix U)ᵀ)-(6:ℝ) • kernel197 U 0 false‖≤ε*staticCost203 ν := by
  have r : ‖T‖≤ε*staticCost44 ν :=
    op192 (mul_nonneg a (abs_nonneg _)) (static44_operator p a s hp)
  have w := row_bounds203 (n:=n) (M:=M) p a s
  have b : ‖Qᵀ*(T*F)‖≤readingScale ν*(ε*staticCost44 ν*forwardCost ν 1) := by
    refine (l2_opNorm_mul _ _).trans ?_
    rw [transpose_norm192]
    exact mul_le_mul w.1 ((l2_opNorm_mul _ _).trans
      (mul_le_mul r w.2 (norm_nonneg _) ((norm_nonneg _).trans r)))
      (norm_nonneg _) (reading_scale_pos _).le
  have d : ‖(energyDriftMatrix U)ᵀ‖≤driftCost ν 1 := by
    rw [transpose_norm192]
    exact op192 (zero_le_one.trans (drift_cost_one zero_le_one)) (energy_drift_bound p zero_le_one a s)
  rw [expansion203 p a s hp]
  constructor
  · rw [sub_right_comm,sub_self,zero_sub,norm_neg]
    exact b
  · rw [Matrix.sub_mul,Matrix.smul_mul,drift_rows203,smul_neg,neg_sub,sub_neg_eq_add,
      add_sub_cancel_right]
    refine (l2_opNorm_mul _ _).trans ((mul_le_mul b d (norm_nonneg _)
      ((norm_nonneg _).trans b)).trans_eq ?_)
    unfold staticCost203
    ring

/-- At l=1 the initial four-point term already has exactly 6K_q.
Later layers have the matrix from (194). -/
def old203 (A : Mat) (ν ε : ℝ) (j : ℕ) : G :=
  if j=0 then (6:ℝ) • kernel197 A 0 false else -(star194 A ν ε*(energyDriftMatrix A)ᵀ)

theorem old_size203 (hp : 0<ε) (j : ℕ) (x : X) :
    layerSize (slots203 x (old203 U ν ε j-(6:ℝ) • kernel197 U 0 false))≤
      ((k+1:ℕ):ℝ)*(ε*staticCost203 ν*layerSize x) := by
  have r : ‖old203 U ν ε j-(6:ℝ) • kernel197 U 0 false‖≤ε*staticCost203 ν := by
    unfold old203
    split
    · rw [sub_self,norm_zero]
      exact mul_nonneg a (static_pos203 ν)
    · exact (static_matrix203 p a s hp).2
  refine (sum_size198 _).trans ((sum_le_sum fun h _ =>
    (leg_size202 _ h x).trans (mul_le_mul_of_nonneg_right r (layer_size_nonneg _))).trans_eq ?_)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

end
end SlabHeat3D.EulerSum
