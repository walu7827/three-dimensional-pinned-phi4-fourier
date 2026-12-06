import SlabHeat3D.Band204Difference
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
local notation "G" => Matrix J J ℝ
open Matrix
local notation "D" => (energyDriftMatrix U)ᵀ

def mask204 (d : ℕ) : Mat := Matrix.diagonal (fun i => if endDepth i.1≤d then 1 else 0)
def mom204 (A : Mat) : G := fromBlocks 0 0 0 A
def up204 (A : Mat) : G := fromBlocks 0 A 0 0
def low204 (A : Mat) : G := fromBlocks 0 0 A 0
def band204 (d : ℕ) : G := fromBlocks (mask204 d) 0 0 (mask204 d)

theorem mask_norm204 (d : ℕ) : ‖(mask204 d : Mat)‖≤1 := by
  rw [mask204,l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  split <;> simp

theorem mask_mul204 {d e : ℕ} (h : e≤d) :
    (mask204 d : Mat)*mask204 e=mask204 e := by
  unfold mask204
  rw [diagonal_mul_diagonal]
  congr 1
  funext i
  split_ifs <;> norm_num
  omega

omit [NeZero M] in
theorem friction204 (hn : 0<n) : (Matrix.diagonal friction : Mat)=mask204 0 := by
  unfold mask204
  congr 1
  funext i
  simp only [friction,endDepth,Fin.ext_iff,Fin.val_zero,Fin.val_last]
  split_ifs <;> norm_num <;> omega

theorem mom_norm204 (A : Mat) : ‖mom204 A‖≤‖A‖ := by
  apply op192 (norm_nonneg _)
  intro x
  have q := array192 (A:=A) le_rfl (fun i => x (.inr i))
  simp [mom204,Fintype.sum_sum_type] at q ⊢
  exact q.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _)) (sq_nonneg _))

theorem up_norm204 (A : Mat) : ‖up204 A‖≤‖A‖ := by
  apply op192 (norm_nonneg _)
  intro x
  have q := array192 (A:=A) le_rfl (fun i => x (.inr i))
  simp [up204,Fintype.sum_sum_type] at q ⊢
  exact q.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _)) (sq_nonneg _))

theorem low_norm204 (A : Mat) : ‖low204 A‖≤‖A‖ := by
  have q := up_norm204 Aᵀ
  rw [transpose_norm192 A,←transpose_norm192 (up204 _)] at q
  simpa [up204,low204,fromBlocks_transpose] using q

theorem drift204 (hn : 0<n) :
    D=fromBlocks 0 (-U) U (-(mask204 0)) := by
  simp [energyDriftMatrix,fromBlocks_transpose,forward_root_symmetric p zero_le_one a s,
    friction204 hn,mask204]

theorem sym204 (hn : 0<n) :
    D+Dᵀ=(-2:ℝ) • mom204 (mask204 0) := by
  rw [drift204 p a s hn,fromBlocks_transpose,mom204,fromBlocks_add,fromBlocks_smul]
  simp [forward_root_symmetric p zero_le_one a s,mask204,two_smul]

end
end SlabHeat3D.EulerSum
