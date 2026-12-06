import SlabHeat3D.Energy220Pair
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
open PacketTopology Fin.CommRing
open scoped ComplexConjugate Interval
local notation "X" => ComplexSlots J (k+1)
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "Λ" => (lossBoard220 (n:=n) (M:=M) ν)
local notation "F" => (Nat.factorial (k+1):ℝ)

theorem energy_re220 (x y : X) :
    energy220 x y=F*(inner ℂ (pack204 x) (pack204 y)).re := by
  change F * inner ℝ (pack204 x) (pack204 y)=_
  rw [PiLp.inner_apply,PiLp.inner_apply,Complex.re_sum]
  rfl

/-- In (220) the loss pairing itself is real. -/
theorem loss_real220 (x : X) :
    (energy220 x (slots203 x Λ) : ℂ)=
      (F:ℂ)*inner ℂ (pack204 x) (pack204 (slots203 x Λ)) := by
  rw [energy_re220,Complex.ofReal_mul]
  congr 1
  apply Complex.conj_eq_iff_re.mp
  rw [inner_conj_symm]
  change inner ℂ (pack204 (∑ h,leg194 Λ h x)) (pack204 x)=
    inner ℂ (pack204 x) (pack204 (∑ h,leg194 Λ h x))
  rw [map_sum,sum_inner,inner_sum]
  apply sum_congr rfl
  intro i _
  simp only [pack204,ContinuousLinearMap.smul_apply,←Complex.coe_smul,inner_smul_left,inner_smul_right]
  congr 1
  congr 1
  rw [PiLp.inner_apply,PiLp.inner_apply]
  have e := adjoint202 Λ i x x
  rw [loss_sym220] at e
  exact e

end
end SlabHeat3D.EulerSum
