import SlabHeat3D.ShortOutputRows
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


theorem short_square_gap (A B : Quad) : rowGap V A B=hsDistance A B :=
  (hs_distance_formula _ _).symm

theorem short_square_approx (A B : Quad) :
    ∃ K,RowHSApprox V A B K (hsDistance A B) := by
  refine ⟨max (rowHS A) (rowHS B),le_max_of_le_left (row_hs_nonneg _),?_,?_,
    (short_square_gap _ _).le⟩
  · intro z
    exact (row_hs_frame A z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (coeff_nonneg _))
  · intro z
    exact (row_hs_frame B z).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (coeff_nonneg _))

theorem short_momentum_rows {A B : Quad} {K e : ℝ} (a : RowHSApprox V A B K e) :
    RowHSApprox V (fun i : I => A (.inr i)) (fun i : I => B (.inr i)) K e := by
  have q := row_approx_join (row_approx_same V zero_le_one (return_momentum_frame (n:=n) (M:=M)))
    (row_approx_flip a)
  have eq (C : Quad) : rowJoin (fun i : I => (Pi.single (.inr i) 1 : J → ℂ))
      (fun j i => C i j)=fun i : I => C (.inr i) := by
    funext i j
    simp [rowJoin,Pi.single_apply,ite_mul]
  rw [eq,eq,mul_zero,one_mul,one_mul,zero_add] at q
  exact q

theorem short_coefficient_frame {t : ℝ} (ht : 0≤t) : ReturnFrame (energyColumn W t) 1 := by
  apply return_frame_flip zero_le_one (A:=fun v j => energyColumn W t j v)
  intro z
  simpa only [energyColumn,mul_comm] using
    transpose_coeff_bound zero_le_one (coefficient_array_contract hν unitSpring he hs ht) z

theorem short_flowed_rows {A B : Quad} {K e t : ℝ} (a : RowHSApprox V A B K e) (ht : 0≤t) :
    RowHSApprox V (flowedMomentumRow W A t) (flowedMomentumRow W B t) K e := by
  have q := row_approx_join (short_momentum_rows a)
    (row_approx_same V zero_le_one (short_coefficient_frame hν he hs ht))
  have eq (C : Quad) : rowJoin (fun i : I => C (.inr i)) (energyColumn W t)=
      flowedMomentumRow W C t := by
    funext i j
    exact sum_congr rfl fun _ _ => mul_comm _ _
  rw [eq,eq,mul_one,one_mul,mul_zero,add_zero] at q
  exact q

def shortInputCost (ν : ℝ) := 144*(1/ν)^6

/-- Only one propagated row depends on the input. Its HS error therefore
enters linearly, with no norm of the approximating polynomial in front. -/
theorem short_input_gap (A B : Quad) {t : ℝ} (ht : 0≤t) :
    hsDistance (fourthOutput W A t) (fourthOutput W B t)≤shortInputCost ν*hsDistance A B := by
  obtain ⟨_,a⟩ := short_square_approx A B
  have p : 0≤1/ν := by positivity
  have h := short_output_rows (row_approx_same V p (return_propagated_frame hν he hs ht))
    (row_approx_same V p (return_position_frame hν he hs)) (short_flowed_rows hν he hs a ht)
  rw [return_products_eq,return_products_eq]
  exact h.trans_eq (by unfold shortInputCost; ring)

end
end SlabHeat3D
