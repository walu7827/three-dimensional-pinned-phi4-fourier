import SlabHeat3D.Local203Chart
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
local notation "K" => physicalHartree n M p zero_le_one a s
local notation "C" => hartreeProfile n M p zero_le_one a s
local notation "Q" => rows203 U⁻¹
local notation "F" => rows203 U
local notation "L" => cubeGreen44 K⁻¹

def residual203 : Mat :=
  Matrix.of fun i j => forceMoment44 C ν ε i j/ε+6*(L*K⁻¹) i j

private theorem basis203 (A : Mat) (i : J) :
    A *ᵥ (fun r => (Pi.single i 1 : J → ℝ) (.inl r))= (rows203 A).col i := by
  cases i <;> funext r <;>
    simp [mulVec,dotProduct,Pi.single_apply,rows203,energyPositionRow,Matrix.col,mul_ite]

/-- R10 (84) in energy coordinates. Symmetry lets the inverse square
root act on the output and the forward square root on the input. -/
theorem ward203 (hp : 0<ε) :
    star194 U ν ε= -(Qᵀ*((Matrix.of fun i j => forceMoment44 C ν ε i j/ε)*F)) := by
  let e := fun i : J => (Pi.single i 1 : J → ℝ)
  have t : forceStaticDifference U C ν ε=forceMoment44 C ν ε := by
    funext i j
    rw [forceStaticDifference,force_harmonic_zero p a s,sub_zero]
    rfl
  ext i j
  have b : forceGap U ν ε (e j) (e i)=forceGap U ν ε (e i) (e j) := by
    simp only [forceGap,mul_comm (chartRead U (e j) _),dotProduct_comm (e j) (e i)]
  rw [star194,Matrix.smul_apply,entry194,b,force_gap_ward p a s,t]
  change (ε^2)⁻¹*(-ε*((U⁻¹ *ᵥ (fun r => e i (.inl r))) ⬝ᵥ
    (Matrix.of (forceMoment44 C ν ε) *ᵥ (U *ᵥ (fun r => e j (.inl r))))))=_
  rw [basis203,basis203]
  simp only [dotProduct,mulVec,Matrix.col,neg_apply,Matrix.mul_apply,transpose_apply,of_apply,
    mul_sum,←sum_neg_distrib]
  apply sum_congr rfl; intro r _
  apply sum_congr rfl; intro v _
  field_simp

/-- The full remainder of (95) is sandwiched between the two chart maps. -/
theorem expansion203 (hp : 0<ε) :
    star194 U ν ε=(6:ℝ) • (Qᵀ*(L*Q))-Qᵀ*(residual203 p a s*F) := by
  have e : residual203 p a s (n:=n) (M:=M)=
      (Matrix.of fun i j => forceMoment44 C ν ε i j/ε)+(6:ℝ) • (L*K⁻¹) := rfl
  rw [ward203 p a s hp,e,Matrix.add_mul,Matrix.smul_mul,Matrix.mul_assoc L,
    green_rows203,Matrix.mul_add,Matrix.mul_smul]
  abel

end
end SlabHeat3D.EulerSum
