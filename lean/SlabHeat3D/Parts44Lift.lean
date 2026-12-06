import SlabHeat3D.Parts44Rows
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
local notation "Vol" => slabVolume n M

/-- The two actual labelled terms in (126), with the position legs
restored on the same site l. -/
def liftPair44 (v w : S → ℂ) (x y : J) :=
  9*((∑ l,pos44 l x*pos44 l y*v l)+(∑ l,pos44 l x*pos44 l y*w l))

theorem liftPair44_size (v w : S → ℂ) :
    size44 (liftPair44 v w)≤9*(siteRMS44 v+siteRMS44 w) := by
  let g := fun (z : S → ℂ) (i : J × J) => ∑ l,pos44 l i.1*pos44 l i.2*z l
  have e (z) : cLength (g z)≤cLength z := by
    have h := return_frame_flip (mul_nonneg zero_le_one zero_le_one)
      (stack44_frame zero_le_one zero_le_one pos44_frame pos44_frame) z
    simpa only [stack44,g,one_mul,mul_comm (z _)] using h
  have f := (coeff_add (g v) (g w)).trans (add_le_add (e v) (e w))
  unfold size44 rowHS liftPair44 siteRMS44
  rw [length_mul,show ‖(9:ℂ)‖=(9:ℝ) by norm_num,←mul_add,mul_left_comm _ (9:ℝ)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left f (by positivity)) (by norm_num)

theorem liftPair44_gap (v w x y : S → ℂ) :
    rowGap Vol (liftPair44 v w) (liftPair44 x y)≤
      9*(siteRMS44 (v-x)+siteRMS44 (w-y)) := by
  have e : liftPair44 v w-liftPair44 x y=liftPair44 (v-x) (w-y) := by
    funext i j
    simp only [Pi.sub_apply,liftPair44,mul_sub,sum_sub_distrib]
    ring
  unfold rowGap
  rw [e]
  exact liftPair44_size _ _

end
end SlabHeat3D.EulerSum
