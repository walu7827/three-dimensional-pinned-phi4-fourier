import SlabHeat3D.Period44Limit
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
open PacketTopology ProbabilityTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192

variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)

local notation "Rows" => S → J → ℂ
local notation "Quad" => J → J → ℂ
local notation "Vol" => slabVolume n M

/-- The two exchanges are kept together when replacing the inner
diagonal in (125). The bound is uniform in the propagation time. -/
theorem period44_exchange {P Q R : Rows} {b : ℝ} (p : 0≤b)
    (u : ReturnFrame P b) (v : ReturnFrame Q b) (r : ReturnFrame R b) :
    ReturnFrame (exchange44 P Q R) (2*b^3) := by
  have f {X Y : Rows} (x : ReturnFrame X b) (y : ReturnFrame Y b) :=
    (row_approx_product (row_momentum_gap (row_approx_same Vol p x))
      (row_approx_join (row_approx_same Vol p y) (row_approx_same Vol p r))).first
  intro z
  have h := (coeff_add _ _).trans (add_le_add (f u v z) (f v u z))
  simp only [exchange44,mul_add,sum_add_distrib,mul_comm (rowJoin P R _ _)]
  exact h.trans_eq (by ring)

theorem period44_pair {P Q R Y Z : Rows} {b : ℝ} (p : 0≤b)
    (u : ReturnFrame P b) (v : ReturnFrame Q b) (r : ReturnFrame R b)
    (y : ReturnFrame Y b) (z : ReturnFrame Z b) (D E : Quad) :
    rowGap Vol (sameTrace44 D false (exchangeBlock44 R P Q Y Z))
      (sameTrace44 E false (exchangeBlock44 R P Q Y Z))≤
      2*b^5*((Real.sqrt Vol)⁻¹*cLength (fun l => D (.inl l) (.inl l)-E (.inl l) (.inl l))) := by
  let w := fun l : S => D (.inl l) (.inl l)-E (.inl l) (.inl l)
  let a := fun i => ∑ l,w l*exchange44 P Q R i l
  have t := period44_exchange p u v r w
  have h := return_frame_flip (mul_nonneg p p) (stack44_frame p p y z) a
  have g := h.trans (mul_le_mul_of_nonneg_left t (mul_nonneg p p))
  have eq : (fun j : J × J =>
      sameTrace44 D false (exchangeBlock44 R P Q Y Z) j.1 j.2-
      sameTrace44 E false (exchangeBlock44 R P Q Y Z) j.1 j.2)=
      fun j => ∑ i,a i*stack44 Y Z i j := by
    funext j
    simp only [same44_positions,a,w,stack44,sub_mul,sum_sub_distrib,mul_assoc]
  unfold rowGap rowHS
  simp only [Pi.sub_apply,eq]
  exact (mul_le_mul_of_nonneg_left g (show 0≤(Real.sqrt Vol)⁻¹ by positivity)).trans_eq
    (by change _=2*b^5*((Real.sqrt Vol)⁻¹*cLength w); ring)

end
end SlabHeat3D.EulerSum
