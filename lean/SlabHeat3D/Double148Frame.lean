import SlabHeat3D.Double148Graph
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

theorem frameOp148 {I : Type*} [Fintype I] [DecidableEq I] {F : I → I → ℂ}
    {b : ℝ} (k : 0≤b) (h : ReturnFrame F b) : ‖energyOp F‖≤b := by
  apply energy_op_bound _ k
  intro x
  simpa only [mul_comm (_ : ℂ)] using h x

theorem frameConj148 {X Y : Type} [Fintype X] [Fintype Y] {F : X → Y → ℂ}
    {b : ℝ} (h : ReturnFrame F b) : ReturnFrame (fun i j => conj (F i j)) b := by
  intro z
  have e {Z : Type} [Fintype Z] (x : Z → ℂ) : cLength (fun i => conj (x i))=cLength x := by
    simp [cLength,cMass]
  rw [←e (Z:=X)]
  have t := h (fun i => conj (z i))
  rw [e] at t
  simpa only [map_sum,map_mul,starRingEnd_self_apply] using t

theorem framePair148 {X Y : Type*} [Fintype X] [Fintype Y] {F G : X → Y → ℂ}
    {D : Y → Y → ℂ} {b d : ℝ} (k : 0≤b) (l : 0≤d)
    (f : ReturnFrame F b) (g : ReturnFrame G b) (h : ReturnFrame D d) :
    ReturnFrame (fun i j => cPair D (F i) (G j)) (b*(d*b)) := by
  have q := return_frame_join k (mul_nonneg l k) f
    (return_frame_flip (mul_nonneg l k) (return_frame_join l k h g))
  simpa only [cPair,mul_sum,mul_assoc] using q

theorem frameRaise148 {X Y : Type*} [Fintype X] [Fintype Y] {F : X → Y → ℂ}
    {b d : ℝ} (h : ReturnFrame F b) (k : b≤d) : ReturnFrame F d :=
  fun x => (h x).trans (mul_le_mul_of_nonneg_right k (coeff_nonneg _))

end
end SlabHeat3D.EulerSum
