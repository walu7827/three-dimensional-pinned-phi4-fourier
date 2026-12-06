import SlabHeat3D.Join199Error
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

variable (B : ℝ)
local notation "R₀" => growingWindows B n
local notation "w₀" => fun η => paperWeights R₀ (fun _ => 1) (η/n)

/-- Paper layer l=i+2, with the prefactor of (199) already included. -/
def weightedGap199 (η : ℝ) (i : ℕ) (x : ComplexSlots J 2) :=
  (ε:ℂ)^i*secondGap199 p a s B η (k:=layerPred (i+1)) (layerY U R₀ (w₀ η) x (i+2))

theorem weighted_bound199 (hn : 0<n) (η : ℝ) (i : ℕ) (x : ComplexSlots J 2)
    {b : ℝ} (h : ‖secondGap199 p a s B η
      (slabV195 U B (η/n) x (i+1)).val‖≤ε^2*b) :
    ‖weightedGap199 p a s B η i x‖≤(ε*Real.sqrt n)^(i+2)*b := by
  let y : ComplexSlots J (layerPred (i+1)+3) := layerY U R₀ (w₀ η) x (i+2)
  have pos : 0<Real.sqrt n := Real.sqrt_pos_of_pos (by positivity)
  have ne : (Real.sqrt n:ℂ)≠0 := by exact_mod_cast pos.ne'
  have e : y=(((Real.sqrt n)^(i+2):ℝ):ℂ) • (slabV195 U B (η/n) x (i+1)).val := by
    change y=_ • ((((Real.sqrt n):ℂ)⁻¹)^(i+2) • y)
    rw [Complex.ofReal_pow,inv_pow,smul_inv_smul₀ (pow_ne_zero _ ne)]
  change ‖(ε:ℂ)^i*secondGap199 p a s B η y‖≤_
  rw [e,scale_gap199,norm_mul,norm_mul,norm_pow,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg a,abs_of_nonneg (pow_nonneg pos.le _)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (pow_nonneg pos.le _))
    (pow_nonneg a _)).trans_eq (by ring)

end
end SlabHeat3D.EulerSum
