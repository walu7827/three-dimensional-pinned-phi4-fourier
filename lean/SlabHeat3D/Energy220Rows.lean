import SlabHeat3D.Energy220Loss
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 8192

variable {n M k : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "Mat" => Matrix I I ℝ
open PacketTopology Fin.CommRing
open scoped ComplexConjugate Interval
local notation "G" => Matrix J J ℝ
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "L" => ((k+1:ℕ):ℝ)

def pos220 : G := diagonal (fun i => if packetMomentum i then 0 else 1)

theorem pos_norm220 : ‖(pos220 : G)‖≤1 := by
  rw [pos220,l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  split <;> simp

theorem pos_apply220 (A : G) (i j : J) :
    ((pos220 : G)*A) i j=if packetMomentum i then 0 else A i j := by
  rw [pos220,diagonal_mul]
  split <;> simp

/-- Project (205) before estimating. The full return integral has only
momentum rows, for the same cutoff as (218). -/
theorem pos_local220 (U : Mat) (B : ℝ) :
    pos220*localMatrix203 U (2*B)=(6:ℝ) • kernel197 U 0 false := by
  have d : pos220*kernel197 U 0 false=kernel197 U 0 false := by
    ext i j
    rw [pos_apply220]
    cases i <;> cases j <;> simp [packetMomentum,kernel197,siteReadingRow,chartEntry]
  have z (t : ℝ) : pos220*returnMatrix203 U t=0 := by
    have e : pos220*kernel197 U t true=0 := by
      ext i j
      rw [pos_apply220]
      cases i <;> cases j <;> simp [packetMomentum,kernel197,siteReadingRow,chartEntry]
    rw [returnMatrix203,←mul_assoc,e,zero_mul]
  let f : G →L[ℝ] G := (LinearMap.mulLeft ℝ (pos220 : G)).toContinuousLinearMap
  have q := f.integral_comp_comm
    ((return_cont203 U).continuousOn.integrableOn_compact (μ:=volume)
      (isCompact_Icc (a:=(0:ℝ)) (b:=(2*B+1)*n)))
  change (∫ t in Icc (0:ℝ) ((2*B+1)*n),pos220*returnMatrix203 U t)=
    pos220*baseReturn218 U B at q
  simp only [z,integral_zero] at q
  rw [←local_return218,mul_sub,mul_smul_comm,d,ret218,mul_smul_comm,←q,smul_zero,sub_zero]

end
end SlabHeat3D.EulerSum
