import SlabHeat3D.Band204Loss
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {n M k : ℕ} [NeZero M] {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "J" => SlabCoord (Site n M)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
local notation "X" => ComplexSlots J (k+1)
local notation "P" => propMatrix192
open Matrix
local notation "D" => (energyDriftMatrix U)ᵀ

local notation "T" => mom204 (mask204 0 : Mat)

theorem face_deriv204 (h : Fin (k+1)) (x : X) (j : ℕ) (t : ℝ) :
    HasDerivAt (fun v => pack204 (leg194 (T*D^j*P U v) h x))
      (pack204 (leg194 (T*D^(j+1)*P U t) h x)) t := by
  rw [pow_succ,←mul_assoc T]
  exact leg_deriv204 U _ h x t

theorem face_bound204 {η b : ℝ} (h : Fin (k+1)) (x : X)
    (hx : tensorEstimate201 U η x b) (j : ℕ) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖pack204 (leg194 (T*D^j*P U t) h x)‖≤driftCost ν 1^j*|b| := by
  have cp := zero_le_one.trans (drift_cost_one (ν:=ν) (g:=1) zero_le_one)
  have d : ‖D‖≤driftCost ν 1 := by
    rw [transpose_norm192]
    exact op192 cp (energy_drift_bound p zero_le_one a s)
  have e : ‖T‖≤1 := (mom_norm204 _).trans (mask_norm204 _)
  have g : ‖T*D^j*P U t‖≤driftCost ν 1^j := calc
    _ ≤ ‖T*D^j‖*‖P U t‖ := norm_mul_le ..
    _ ≤ (1*driftCost ν 1^j)*1 := mul_le_mul
      ((norm_mul_le T (D^j)).trans (mul_le_mul e ((norm_pow_le D j).trans
        (pow_le_pow_left₀ (norm_nonneg _) d _)) (norm_nonneg _) zero_le_one))
      (prop_norm202 p a s ht.1) (norm_nonneg _) (by positivity)
    _ = _ := by ring
  rw [pack_norm204]
  exact (leg_size202 _ h x).trans (mul_le_mul g (hx.1.trans (le_abs_self b))
    (layer_size_nonneg _) (by positivity))

end
end SlabHeat3D.EulerSum
