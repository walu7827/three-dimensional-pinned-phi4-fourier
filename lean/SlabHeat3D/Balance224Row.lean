import SlabHeat3D.Balance224Leg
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
local notation "Λ" => (lossBoard220 (n:=n) (M:=M) ν)
local notation "j" => ((k+1:ℕ):ℝ)
open scoped Interval

include p in
theorem row224 (a : 0≤ε) (s : 3*ε<ν^4) (hn : 0<n) (P Q : RealPoly211)
    {d t : ℝ} (x v f : X)
    (eq : let U := hartreeEnergyRoot n M p zero_le_one a s
          v=(n:ℝ) • slots203 x (drift214 U ε P Q)-d • x+f)
    (h : let U := hartreeEnergyRoot n M p zero_le_one a s
         energy220 x (slots203 x (board211 P Q (energyDriftMatrix U)ᵀ))≤
           -energy220 x (slots203 x Λ)+j*δ*(F*layerSize x^2)+t) :
    let b := (n:ℝ)*ε^2
    energy220 x v≤(b*δ*j-d)*energy220 x x-b*energy220 x (slots203 x Λ)+
      energy220 x f+b*t := by
  dsimp only at eq h ⊢
  rw [←energy_self220] at h
  rw [eq,drift214]
  simp only [map_add,map_sub,map_smul,smul_eq_mul]
  have u := mul_le_mul_of_nonneg_left (dissipative224 p a s hn x) (Nat.cast_nonneg n : (0:ℝ)≤n)
  have v' := mul_le_mul_of_nonneg_left h (show (0:ℝ)≤(n:ℝ)*ε^2 by positivity)
  linarith

end
end SlabHeat3D.EulerSum
