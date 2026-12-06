import SlabHeat3D.Mixed44Root
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing ProbabilityTheory
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix J J ℂ
local notation "Vol" => slabVolume n M

local notation "Square" => Matrix S S ℂ

/-- The two orders are compared separately. Only the fixed translations
commute. Both comparisons end at exactly the same scalar convolution. -/
theorem mixed44_product {V H : Square} {P Q : Shifts44} {u v t : ℝ}
    (a : RowHSApprox Vol V P.board u t) (b : RowHSApprox Vol H Q.board v t) :
    let Z := (P.product Q).product P
    let c := u*v*u
    let e := u*(u*(v*t+u*t)+u*v*t)+c*t
    RowHSApprox Vol (Matrix.fromBlocks 0 (-(V*H*V*V)) (-(V*(V*H*V))) 0 : Mat)
      (board44 (switchTerms44 (Z.product P).neg.mode)) (c*u) (e+e) := by
  intro Z c e
  have g : RowHSApprox Vol (V*H*V) Z.board c (u*(v*t+u*t)+u*v*t) := by
    unfold Z c
    rw [Shifts44.board_product,Shifts44.board_product]
    exact mixed44_mul (mixed44_mul a b) a
  rw [Shifts44.exchange,Shifts44.board_neg,Shifts44.board_product]
  apply mixed44_blocks (mixed44_neg (mixed44_mul g a))
  rw [Z.board_comm P]
  have w := mixed44_neg (mixed44_mul a g)
  rw [mul_comm u c,add_comm (c*t)] at w
  exact w

end
end SlabHeat3D.EulerSum
