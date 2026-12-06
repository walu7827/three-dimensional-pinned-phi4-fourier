import SlabHeat3D.BareLinkNorm
import SlabHeat3D.BareFourNorm
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

open Fin.CommRing Matrix ProbabilityTheory
variable {n M : ℕ} [NeZero M] {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν X L : ℝ}
local notation "I" => Site n M
local notation "V" => slabVolume n M
local notation "Fn" => PacketPoint → ℂ
local notation "Side" => PacketPoint → Bool → ℂ

/-- R9 (79), using one maximum and two position square sums for 6,
and both position maxima and the two mixed square sums for 18. -/
theorem bare_contraction_decay {P R H S : Side} {K A B C D : ℝ}
    (kp : 0≤K) (ap : 0≤A) (bp : 0≤B) (cp : 0≤C) (dp : 1≤D)
    (p : BareRowMax X P K) (r : BareRowMax X R K)
    (h : BareRowL2 X H A) (s : BareRowL2 X S B)
    (d : ∀ z,D*‖localCoefficient (shiftLink P R) X z‖≤C) :
    let a := shiftLink P R
    D*‖6*localFour a a a (shiftLink H S) X+
      18*localFour a a (shiftLink H R) (shiftLink P S) X‖≤
      (6*C*2*(2*(K*K))^2+18*C*C*(2*K)^2)*A*B := by
  dsimp only
  have pos : 0<D := zero_lt_one.trans_le dp
  have m (z) : ‖localCoefficient (shiftLink P R) X z‖≤C/D :=
    (le_div_iff₀ pos).mpr (by rw [mul_comm]; exact d z)
  have pp : BareRowL2 X P K := fun j => bare_l2_bounded (p j).1 kp (p j).2
  have six := bare_six_norm (div_nonneg cp pos.le) (by positivity) m (bare_link_entry h s)
    (bare_link_right pp r kp)
  have eighteen := bare_four_norm (div_nonneg cp pos.le) (div_nonneg cp pos.le) m m
    (bare_link_right h r kp) (bare_link_left p kp s)
  have small : C/D≤C := div_le_self cp dp
  have b := eighteen.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left small (div_nonneg cp pos.le)) (by positivity))
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) pos.le).trans
  rw [norm_mul,norm_mul,Complex.norm_ofNat,Complex.norm_ofNat]
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left six (by norm_num : (0:ℝ)≤6))
    (mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ)≤18))) pos.le).trans_eq ?_
  field_simp

end
end SlabHeat3D
