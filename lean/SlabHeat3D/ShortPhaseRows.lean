import SlabHeat3D.ShortReadHS
import SlabHeat3D.ShortInputRows
import SlabHeat3D.RecordTimeCut
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Matrix Interval
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
local notation "Quad" => J → J → ℂ
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "unitSpring" => (zero_le_one : (0:ℝ)≤1)
local notation "W" => hartreeEnergyRoot n M hν unitSpring he hs
local notation "V" => slabVolume n M

theorem short_pair_size {A : Quad} {K : ℝ} (p : 0≤K) (a : PairBound A K) :
    (Real.sqrt V)⁻¹*rowHS A≤Real.sqrt 2*K := by
  have k := mul_nonneg (norm_nonneg (1/2:ℂ)) p
  have z : layerSize (halfSlots A)≤Real.sqrt 2*(‖(1/2:ℂ)‖*K) :=
    quadratic_matrix_size _ k (input_row_mass k (input_pair_scale a (1/2)))
  rw [short_half_size,mul_left_comm (Real.sqrt 2)] at z
  exact le_of_mul_le_mul_left z (by norm_num)

theorem short_output_size {A : Quad} {K t : ℝ} (p : 0≤K) (a : PairBound A K) (ht : 0≤t) :
    (Real.sqrt V)⁻¹*rowHS (fourthOutput W A t)≤shortInputCost ν*(Real.sqrt 2*K) := by
  have u := short_input_gap hν he hs A 0 ht
  have z : fourthOutput W 0 t=0 := by simp [fourthOutput]
  rw [z,←short_square_gap,←short_square_gap,rowGap,rowGap,sub_zero,sub_zero] at u
  exact u.trans (mul_le_mul_of_nonneg_left (short_pair_size p a)
    (by unfold shortInputCost; positivity))

/-- Remove only the inner phase. The original source still has frequency ξ. -/
theorem short_phase_rows {A : Quad} {K L t : ℝ} (p : 0≤K) (a : PairBound A K)
    (ht : t ∈ Set.Icc (0:ℝ) L) (D : Quad) (ξ : ℝ) :
    hsDistance (fun i j => portPhase ξ t*fourthOutput W A t i j) (fourthOutput W D t)≤
      |ξ| *L*(shortInputCost ν*(Real.sqrt 2*K))+shortInputCost ν*hsDistance A D := by
  have q : ‖portPhase ξ t-1‖≤|ξ| *L := by
    have u := Real.norm_exp_I_mul_ofReal_sub_one_le (x:=ξ*t)
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg ht.1,mul_comm Complex.I] at u
    exact u.trans (mul_le_mul_of_nonneg_left ht.2 (abs_nonneg _))
  refine (hs_distance_triangle _ (fourthOutput W A t) _).trans
    (add_le_add ?_ (short_input_gap hν he hs A D ht.1))
  rw [hs_distance_formula]
  have e (z : ℂ) : portPhase ξ t*z-z=(portPhase ξ t-1)*z := by ring
  change (Real.sqrt V)⁻¹*cLength (fun v : J × J =>
    portPhase ξ t*fourthOutput W A t v.1 v.2-fourthOutput W A t v.1 v.2)≤_
  simp_rw [e]
  rw [length_mul,mul_left_comm]
  exact mul_le_mul q (short_output_size hν he hs p a ht.1)
    (mul_nonneg (by positivity) (coeff_nonneg _)) ((norm_nonneg _).trans q)

end
end SlabHeat3D
