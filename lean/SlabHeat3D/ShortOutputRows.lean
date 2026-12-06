import SlabHeat3D.ShortRowSymmetric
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
local notation "V" => slabVolume n M

local notation "Rows" => I → J → ℂ

theorem row_momentum_gap {P Q : Rows} {K e : ℝ} (a : RowHSApprox V P Q K e) :
    RowHSApprox V (returnMomentum P) (returnMomentum Q) K e := by
  have b := row_approx_join a (row_approx_same V zero_le_one (return_momentum_frame (n:=n) (M:=M)))
  have eq (A : Rows) : rowJoin A (fun i : I => (Pi.single (.inr i) 1 : J → ℂ))=returnMomentum A := by
    funext i j
    simp [rowJoin,Pi.single_apply,mul_ite,returnMomentum]
  rw [eq,eq,mul_one,one_mul,mul_zero,add_zero] at b
  exact b

/-- R9 §3 with two contracted legs. Each term has three propagated
position rows, three static position rows and one propagated input row.
An error in any one of them is measured in normalized HS. -/
theorem short_output_rows {P P' R R' Y Y' : Rows} {p r y a b c : ℝ}
    (hp : RowHSApprox V P P' p a) (hr : RowHSApprox V R R' r b)
    (hy : RowHSApprox V Y Y' y c) :
    hsDistance (returnProducts P R Y) (returnProducts P' R' Y')≤
      144*(3*p^2*r^3*y*a+3*p^3*r^2*y*b+p^3*r^3*c) := by
  have h := row_approx_join hp hr
  have m := row_momentum_gap hp
  have u := row_symmetric_gap (row_approx_product (row_approx_product h m) h) hy hr
  have v := row_symmetric_gap (row_approx_product (row_approx_product h m)
    (row_approx_join hy hr)) hp hr
  have w := row_symmetric_gap (row_approx_product (row_approx_product h (row_momentum_gap hy)) h) hp hr
  have g := row_gap_add (row_gap_add (row_gap_scale u 18) (row_gap_scale v 36)) (row_gap_scale w 18)
  rw [hs_distance_formula]
  refine g.trans_eq ?_
  norm_num
  ring

end
end SlabHeat3D
