import SlabHeat3D.Pair194Estimate
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix PacketTopology
open scoped Matrix Topology Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 8192
variable {n M k : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "Mat" => Matrix I I ℝ
local notation "G" => Matrix J J ℝ
local notation "X" => ComplexSlots J k
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s

local notation "γ" => gibbs n M ν 1 ε

local notation "Δ" => cov194 U γ-1
local notation "Y" => ComplexSlots J (k+1)

theorem scaled_leg194 (h : Fin k) (K : X) :
    leg194 Δ h K=(ε:ℂ)^2 • leg194 (star194 U ν ε) h K := by
  rw [←scale194]
  funext x
  simp only [leg194,Matrix.smul_apply,smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_pow,
    Pi.smul_apply,mul_sum,mul_assoc]

theorem compose194 (D : G) (B : Mat) (h : Fin (k+1)) (K : Y) :
    leg194 D h (driftLeg B h K)=leg194 (D*(energyDriftMatrix B)ᵀ) h K := by
  funext x
  simp only [leg194,driftLeg,Function.update_self,Function.update_idem,Matrix.mul_apply,
    Matrix.transpose_apply,Complex.ofReal_sum,Complex.ofReal_mul,mul_sum,sum_mul,mul_assoc]
  exact sum_comm

/-- The same-leg product occurs only in the subtracted Gram term. -/
def massShift194 (D : G) (B : Mat) (K : Y) : Y :=
  -∑ h,leg194 (D*(energyDriftMatrix B)ᵀ) h K

theorem sum_drift194 (D : G) (B : Mat) (K : Y) :
    partial194 D univ (harmonicAction B K)=∑ h,partial194 D univ (driftLeg B h K) := by
  funext x
  simp only [partial194,harmonicAction,Finset.sum_apply,mul_sum]
  exact sum_comm

end
end SlabHeat3D.EulerSum
