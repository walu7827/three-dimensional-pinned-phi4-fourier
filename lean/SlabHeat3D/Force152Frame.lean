import SlabHeat3D.Force152Tensor
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix J J ℂ
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
open Matrix

include a in
theorem forceRows152_frame {A : Mat} {d : ℝ} (k : 0≤d) (h : PairBound A d) :
    ReturnFrame (forceRows152 ε A) (ε*d) := by
  have r := return_frame_join zero_le_one k (return_momentum_frame (n:=n) (M:=M))
    (return_frame_flip k (row_frame_of_pair k h))
  simp only [one_mul] at r
  have q : ReturnFrame (fun i b => A (.inr i) b) d := by
    simpa [Pi.single_apply,ite_mul] using r
  have t := innerFrame148_scale a q (fun _ => -(ε:ℂ)) (fun _ => by simp [abs_of_nonneg a])
  unfold forceRows152
  simpa only [mul_neg,neg_mul] using t

def forceCost152 (ν B d D : ℝ) :=
  (1+1/ν)*(12*B*D*cost152 ν d)*(1+1/ν)

theorem forceRows152_board (hp : 0<ε) {A : Mat} {B d D : ℝ} (hb : 0≤B)
    (k : 0≤d) (h : PairBound A d) (m : (n:ℝ)*ε^2≤D) (ξ : ℝ) :
    let Y := forceRows152 ε (forceHessian152 p a s A (B*n) ξ)
    ReturnFrame Y (forceCost152 ν B d D) ∧
      ∀ l b,Y (mirrorSite l) (packetMirror b)= -Y l b := by
  intro Y
  have c := cost152_nonneg ν d
  let L := 6*((B*n-0)*(cost152 ν d*ε))
  have u : 0≤L := by unfold L; rw [sub_zero]; positivity
  have b : PairBound (rawQ152 p a s A (B*n) ξ) L :=
    collect152_bound _ (fun v w y z =>
      (q152_bounds p a s hp k h le_rfl (by positivity : 0≤B*n) v w y z ξ).1)
  constructor
  · apply frameRaise148 (forceRows152_frame a (by positivity) (hessian152_bound p a s u b))
    refine le_trans (b:=forceCost152 ν B d ((n:ℝ)*ε^2)) (le_of_eq ?_) ?_
    · unfold forceCost152 L
      ring
    · unfold forceCost152
      gcongr
  · intro l j
    have e := hessian152_mirror p a s (rawQ152 p a s A (B*n) ξ) (.inr l) j
    change hessian152 U _ (.inr (mirrorSite l)) (packetMirror j)=_ at e
    unfold Y forceRows152 forceHessian152
    rw [e,neg_neg,mul_neg,neg_neg]

end
end SlabHeat3D.EulerSum
