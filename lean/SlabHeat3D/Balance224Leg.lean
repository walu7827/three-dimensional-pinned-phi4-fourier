import SlabHeat3D.Balance224Grid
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
local notation "X" => ComplexSlots J (k+1)
local notation "F" => (Nat.factorial (k+1):ℝ)
variable {B ν ε ℓ : ℝ}
variable (p : 0<ν) {α δ : ℝ}
local notation "G" => Matrix J J ℝ
local notation "Λ" => (lossBoard220 (n:=n) (M:=M) ν)
local notation "j" => ((k+1:ℕ):ℝ)
open scoped Interval

open private power204 from SlabHeat3D.Band204Loss

include p in
theorem dissipative224 (a : 0≤ε) (s : 3*ε<ν^4) (hn : 0<n) (x : X) :
    energy220 x (slots203 x
      (energyDriftMatrix (hartreeEnergyRoot n M p zero_le_one a s))ᵀ)≤0 := by
  change F*inner ℝ (pack204 x) (pack204 (∑ h,leg194 _ h x))≤0
  rw [map_sum,inner_sum]
  refine mul_nonpos_of_nonneg_of_nonpos (by positivity) (sum_nonpos fun h _ => ?_)
  rw [power204 p a s hn]
  exact neg_nonpos.mpr (sq_nonneg _)

/-- The scalar interval [0,‖λ‖∞] is inherited by each leg.
Only summing the j legs introduces the factor j. -/
theorem legs224 (x : X) :
    0≤energy220 x (slots203 x Λ) ∧
      energy220 x (slots203 x Λ)≤sup224 p*j*energy220 x x := by
  let r := sup224 p/2
  have e : slots203 x (1:G)=j • x := by
    change (∑ i,leg194 1 i x)=_
    simp only [one204,sum_const,card_univ,Fintype.card_fin,Nat.cast_smul_eq_nsmul]
  have b := energy_legs220 (Λ-r • (1:G)) x le_rfl (fun i =>
    (leg_size202 _ i x).trans
      (mul_le_mul_of_nonneg_right (centered224 p) (layer_size_nonneg x)))
  rw [map_sub,map_smul,e,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,abs_le] at b
  rw [energy_self220] at b ⊢
  unfold r at b
  constructor <;> linarith

end
end SlabHeat3D.EulerSum
