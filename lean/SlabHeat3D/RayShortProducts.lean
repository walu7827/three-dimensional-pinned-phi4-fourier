import SlabHeat3D.RayShortMatched
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

local notation "Field₀" => ℝ → PacketPoint → ℂ
local notation "Line" => PacketPoint → Bool → ℂ

def RayLineLimit (L : ℝ) (a : ℕ → ℝ → Line) (p : ℝ → Line) :=
  ∀ i,RayShortLimit L (fun n t x => a n t x i) (fun t x => p t x i)

variable {L : ℝ} {p r y : ℝ → Line} {P R Y : ℕ → ℝ → Line}

theorem ray_short_link (a : RayLineLimit L P p) (b : RayLineLimit L R r) :
    RayShortLimit L (fun n t => shiftLink (P n t) (R n t)) (fun t => shiftLink (p t) (r t)) := by
  unfold shiftLink
  simp only [Fintype.sum_bool]
  exact ray_short_add (ray_short_mul (a true) (ray_short_reverse (b true)))
    (ray_short_mul (a false) (ray_short_reverse (b false)))

theorem ray_short_symmetric {h : Field₀} {H : ℕ → Field₀} (g : RayShortLimit L H h)
    (a : RayLineLimit L P p) (b : RayLineLimit L R r) (i j : Bool) :
    RayShortLimit L (fun n t x => shiftSymmetric (H n t) (P n t) (R n t) x i j)
      (fun t x => shiftSymmetric (h t) (p t) (r t) x i j) := by
  have q (v w) := ray_short_mul (ray_short_reverse (a v)) (ray_short_mul g (b w))
  exact ray_short_add (q i j) (ray_short_reverse (q j i))

theorem ray_short_products (a : RayLineLimit L P p) (b : RayLineLimit L R r)
    (c : RayLineLimit L Y y) (i j : Bool) :
    RayShortLimit L (fun n t x => shiftProducts (P n t) (R n t) (Y n t) x i j)
      (fun t x => shiftProducts (p t) (r t) (y t) x i j) := by
  have h := ray_short_link a b
  have v := ray_short_matched h (a true)
  have k (z : ℂ) := ray_short_fixed L (f:=fun _ _ => z) continuous_const
  exact ray_short_add (ray_short_add
    (ray_short_mul (k 18) (ray_short_symmetric (ray_short_matched v h) c b i j))
    (ray_short_mul (k 36) (ray_short_symmetric
      (ray_short_matched v (ray_short_link c b)) a b i j)))
    (ray_short_mul (k 18) (ray_short_symmetric
      (ray_short_matched (ray_short_matched h (c true)) h) a b i j))

end
end SlabHeat3D
