import SlabHeat3D.Limit222Physical
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
open scoped ContDiff
open PacketTopology Fin.CommRing
open scoped Real SchwartzMap FourierTransform ComplexConjugate

variable {n M k l : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "Mat" => Matrix I I ℝ
local notation "X" => ComplexSlots J (k+1)
local notation "Y" => ComplexSlots J (k+3)
local notation "F" => (Nat.factorial (k+1):ℝ)
variable {B ν ε ℓ : ℝ}

private theorem unpack223 (x y : X) :
    energy220 x y=(Real.sqrt (slabVolume n M))⁻¹*((Real.sqrt (slabVolume n M))⁻¹*
      (((k+1).factorial:ℂ)*∑ t,conj (x t)*y t).re) := by
  change F*inner ℝ (pack204 x) (pack204 y)=_
  simp only [pack204,ContinuousLinearMap.smul_apply,real_inner_smul_left,real_inner_smul_right]
  have e : inner ℝ (asEuclidean x) (asEuclidean y)=(∑ t,conj (x t)*y t).re := by
    rw [PiLp.inner_apply,Complex.re_sum]
    exact sum_congr rfl (fun t _ => by rw [mul_comm]; rfl)
  rw [e,Complex.mul_re,Complex.natCast_re,Complex.natCast_im]
  ring

/-- R24 §7, using the sign in R22 (195) and both volume factors. -/
theorem adjoint223 (U : Mat) {x : X} {y : Y}
    (hx : x ∈ symmetricTensors J (k+1)) (hy : y ∈ symmetricTensors J (k+3)) :
    energy220 y (complexRaise U⁻¹ x)= -energy220 x (down218 U k y) := by
  have h := factorial_return_pair U⁻¹ ⟨x,hx⟩ ⟨y,hy⟩
  rw [weighted195] at h
  have e : energy220 (complexRaise U⁻¹ x) y=energy220 x (-(down218 U k y)) := by
    rw [unpack223,unpack223]
    exact congrArg (fun z : ℂ => (Real.sqrt (slabVolume n M))⁻¹*
      ((Real.sqrt (slabVolume n M))⁻¹*z.re)) h
  rw [map_neg] at e
  refine Eq.trans ?_ e
  change _ * inner ℝ _ _=_ * inner ℝ _ _
  rw [real_inner_comm]

end
end SlabHeat3D.EulerSum
