import SlabHeat3D.Ret218Ends
import SlabHeat3D.Ret218Move
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
variable {n M k : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "X" => ComplexSlots J (k+1)
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "W" => hartreeEnergyRoot n M p zero_le_one a s
variable (P Q : RealPoly211)
local notation "F" => board211 P Q (energyDriftMatrix W)ᵀ
local notation "A" => drift214 W ε P Q
local notation "U" => fun t : ℝ => NormedSpace.exp (t • A)

open private propagated_size215 from SlabHeat3D.Birth215Start

def moveCost218 (ν L b : ℝ) (k : ℕ) :=
  endCost218 ν k*(((k+3:ℕ):ℝ)*(L*(Real.exp L^(k+3)*(Real.sqrt ((1/ν^2)^3)*b))))

theorem move_nonneg218 (ν : ℝ) {L b : ℝ} (lp : 0≤L) (bp : 0≤b) (k : ℕ) :
    0≤moveCost218 ν L b k := by
  have h := end_nonneg218 ν k
  unfold moveCost218
  positivity

theorem matrix_point218 {t T L b : ℝ} (ht : t ∈ Icc (0:ℝ) T) (short : ε^2*T≤1)
    (lp : 0≤L) (op : ‖F‖≤L) (x : X) (size : layerSize x≤b)
    (sym : x ∈ symmetricTensors J (k+1)) :
    layerSize (newAction218 W (U t) x-action197 W t true x)≤moveCost218 ν L b k*(ε^2*T) := by
  have fix : symSlots x=x := sym_slots_fixed (fun σ => funext (sym σ))
  have eq := new_harmonic218 W t x
  rw [fix] at eq
  rw [←eq,newAction218,newAction218,outside_flow215 p a s P Q,tensor_mul215,fix,
    ←map_sub]
  let y := tensor214 (propMatrix192 W t) (rawRise W⁻¹ x)
  have h : layerSize y≤Real.sqrt ((1/ν^2)^3)*b := by
    have c := propagated_size215 _ (rawRise W⁻¹ x) zero_le_one (prop_norm202 p a s ht.1)
    rw [one_pow,one_mul] at c
    exact c.trans ((start_size218 p a s x).trans
      (mul_le_mul_of_nonneg_left size (Real.sqrt_nonneg _)))
  have u := mul_le_mul_of_nonneg_left ht.2 (sq_nonneg ε)
  have v := extra_move218 (k:=k+2) F lp op (mul_nonneg (sq_nonneg ε) ht.1) (u.trans short) y h
  refine (end_size218 p a s (k:=k) _).trans
    ((mul_le_mul_of_nonneg_left v (end_nonneg218 ν k)).trans ?_)
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_left u (move_nonneg218 ν lp ((layer_size_nonneg x).trans size) k)

end
end SlabHeat3D.EulerSum
