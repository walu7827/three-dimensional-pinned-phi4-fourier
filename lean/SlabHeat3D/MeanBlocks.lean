import SlabHeat3D.CoincidentReturn
import SlabHeat3D.Parts44Diagonal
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
local notation "K" => physicalHartree n M p zero_le_one a s
open Matrix
local notation "Δ" => gap149 U ν ε
local notation "N" => -(K*Δ*K)
local notation "E" => energyPair44 U ν ε
local notation "V" => complexStiffness U
local notation "Z" => scaledPosition44 U ν ε

/-- The lower mixed block of the matrix used in (125), before
division by ε². The inverse root acts on the right. -/
theorem lower151 (hp : 0<ε) :
    complexStiffness (N*U⁻¹)=(ε:ℂ)^2 • (-(V*(V*Z*V))) := by
  have inv := (physical_energy_root_inverse (n:=n) (M:=M) p zero_le_one a s).2.1
  have k : K=U*U := (physical_energy_root_square p zero_le_one a s).symm
  have h : complexStiffness Δ=(ε:ℂ)^2 • Z := by
    ext i j : 1
    change (Δ i j:ℂ)=(ε:ℂ)^2*((Δ i j:ℂ)/(ε:ℂ)^2)
    exact (mul_div_cancel₀ _ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hp.ne'))).symm
  have mul (A T : Root) : complexStiffness (A*T)=complexStiffness A*complexStiffness T := by
    ext i j : 1
    simp [complexStiffness,Matrix.mul_apply]
  have neg (A : Root) : complexStiffness (-A)= -complexStiffness A := by
    ext i j : 1
    simp [complexStiffness]
  rw [k,Matrix.neg_mul,Matrix.mul_assoc (U*U*Δ),Matrix.mul_assoc U U U⁻¹,inv,Matrix.mul_one,
    neg,mul,mul,mul,h,Matrix.mul_smul,Matrix.smul_mul,smul_neg]
  simp only [Matrix.mul_assoc]

theorem blocks151 (hp : 0<ε) :
    let L := complexStiffness (N*U⁻¹)
    (ε:ℂ)^2 • E=fromBlocks 0 Lᵀ L 0 := by
  intro L
  have v : Vᵀ=V := by
    ext i j : 1
    exact congrArg (fun T : Mat => T (.inl i) (.inl j))
      (chart_transpose (physical_energy_root_posDef p zero_le_one a s))
  have z : Zᵀ=Z := by
    ext i j : 1
    change (Δ j i:ℂ)/(ε:ℂ)^2=(Δ i j:ℂ)/(ε:ℂ)^2
    rw [show Δ j i=Δ i j from congrArg (fun T : Root => T i j) (gap149_symm p a s)]
  rw [energyPair44_blocks p a s]
  simp only [L,lower151 p a s hp,transpose_smul,transpose_neg,transpose_mul,v,z,Matrix.mul_assoc]
  ext i j : 1
  cases i <;> cases j <;> simp

end
end SlabHeat3D.EulerSum
