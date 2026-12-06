import SlabHeat3D.Parts152Energy
import SlabHeat3D.PolarWickBalance
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Root" => Matrix S S ℝ
local notation "Mat" => Matrix J J ℂ

variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
open Matrix

/-- Convert an ordered physical coefficient to the symmetric energy
Hessian. Adding the transpose accounts for the half in fourthWick. -/
def hessian152 (W : Root) (X : Mat) : Mat :=
  (complexChart W⁻¹)ᵀ*(X+Xᵀ)*complexChart W⁻¹

def wick152 (W : Root) (X : Mat) := fourthWick W (hessian152 W X)

theorem hessian152_generator (X : Mat) :
    hessian152 U (generator152 U X)=
      polarDriftAction (complexStiffness (energyDriftMatrix U)) (hessian152 U X) := by
  let R := complexChart U⁻¹
  let D := complexStiffness (energyDriftMatrix U)
  have h : drift44 U*R=R*D := by
    unfold drift44 R
    rw [Matrix.mul_assoc,short_chart_cancel _ _
      (physical_energy_root_inverse p zero_le_one a s).2.1,mul_one]
    rfl
  have t := congrArg Matrix.transpose h
  simp only [transpose_mul] at t
  have e : generator152 U X+(generator152 U X)ᵀ=
      (drift44 U)ᵀ*(X+Xᵀ)+(X+Xᵀ)*drift44 U := by
    simp only [generator152,transpose_add,transpose_mul,transpose_transpose,mul_add,add_mul]
    abel
  unfold hessian152 polarDriftAction
  rw [e,mul_add,add_mul,←Matrix.mul_assoc Rᵀ (drift44 U)ᵀ,t]
  change Dᵀ*Rᵀ*(X+Xᵀ)*R+Rᵀ*((X+Xᵀ)*drift44 U)*R=
    Dᵀ*(Rᵀ*(X+Xᵀ)*R)+Rᵀ*(X+Xᵀ)*R*D
  simp only [Matrix.mul_assoc,h]

theorem wick152_add (W : Root) (X Y : Mat) :
    wick152 W (X+Y)=wick152 W X+wick152 W Y := by
  have e : hessian152 W (X+Y)=hessian152 W X+hessian152 W Y := by
    unfold hessian152
    rw [transpose_add,show X+Y+(Xᵀ+Yᵀ)=X+Xᵀ+(Y+Yᵀ) by abel,mul_add,add_mul]
  rw [wick152,e]
  exact fourth_wick_add _ _ _

theorem wick152_scale (W : Root) (c : ℂ) (X : Mat) :
    wick152 W (c • X)=c • wick152 W X := by
  have e : hessian152 W (c • X)=c • hessian152 W X := by
    simp only [hessian152,transpose_smul,←smul_add,Matrix.mul_smul,Matrix.smul_mul]
  rw [wick152,e]
  exact fourth_wick_scale _ _ _

end
end SlabHeat3D.EulerSum
