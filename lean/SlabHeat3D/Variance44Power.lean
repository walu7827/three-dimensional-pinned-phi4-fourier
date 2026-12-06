import SlabHeat3D.Variance44Shift
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Vol" => slabVolume n M

local notation "Four" => ComplexSlots J 4
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "G" => gibbs n M ν 1 ε
local notation "H" => referenceGibbs U

def wickBound44 (ν : ℝ) := 2*Real.sqrt (varianceCost44 ν)

theorem sixTraces44_nonneg (D : J → J → ℂ) (T : Four) : 0≤sixTraces44 D T := by
  have h (u v) := mul_nonneg (show 0≤(Real.sqrt Vol)⁻¹ by positivity)
    (coeff_nonneg (crossTrace44 D u v T))
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (h _ _) (h _ _)) (h _ _)) (h _ _)) (size44_nonneg _)) (size44_nonneg _)

/-- R12 (103), second inequality, in the ordered physical coordinates
needed by R14. All six contractions are counted before symmetrization. -/
theorem r12_103_fourth (T : Four) :
    let f := energyAppellTensor 1 H T
    Real.sqrt (testPower ν 1 ε (fun x => f x-(∫ y,f y ∂G)))≤
      wickBound44 ν*((Real.sqrt Vol)⁻¹*cLength T+sixTraces44 (delta44 U ν ε) T) := by
  intro f
  let D := delta44 U ν ε
  let d := (Real.sqrt Vol)⁻¹*cLength T+sixTraces44 D T
  have c : 0≤varianceCost44 ν := (Real.exp_pos _).le
  have u := mul_nonneg (show 0≤(Real.sqrt Vol)⁻¹ by positivity) (coeff_nonneg T)
  have v := sixTraces44_nonneg D T
  have b {k : ℕ} (hk : k≤4) (K : ComplexSlots J k) (h : (Real.sqrt Vol)⁻¹*cLength K≤d) :
      Real.sqrt (testPower ν 1 ε (energyAppellTensor 1 G K))≤Real.sqrt (varianceCost44 ν)*d := by
    have t := Real.sqrt_le_sqrt (variance44_gram p a s hk K)
    rw [Real.sqrt_mul c,Real.sqrt_sq (mul_nonneg (by positivity) (coeff_nonneg _))] at t
    exact t.trans (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _))
  have z := gibbs_sum_power p zero_le_one a (energy_tensor_growth 1 G T)
    (energy_tensor_growth 1 G (collected44 D T))
    (b le_rfl T (le_add_of_nonneg_right v))
    (b (by decide : 2≤4) _ ((collected44_bound D T).trans (le_add_of_nonneg_left u)))
  unfold f
  rw [variance44_identity p a s,wickBound44,mul_assoc]
  exact z.2

end
end SlabHeat3D.EulerSum
