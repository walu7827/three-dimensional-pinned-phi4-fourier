import SlabHeat3D.ShiftReturnLimit
import SlabHeat3D.FacePeriodicReturn
import SlabHeat3D.PacketPeriodicReturn
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Matrix SchwartzMap
variable {ν ℓ : ℝ} (hν : 0<ν) {m : ℕ → ℕ} [∀ n,NeZero (m n)]
    {ε : ℕ → ℝ} (he : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hm : Tendsto m atTop atTop)
include scale hm

/-- The face clock Bn is independent of the short cutoff L. -/
theorem face_frozen_return (hl : 0<ℓ) {B L : ℝ} (hb : 0≤B) (p : 0≤L) (η : ℝ) :
    FrozenReturn (m:=m) hν he B L η (fun n H => faceHessian H (η/n))
      (fun j x => slabSymbol (faceFejer ν ℓ η ℓ j) x) :=
  shift_return_limit hν he hb p hm _ (faceFejer ν ℓ η ℓ) (face_blocks ν ℓ η ℓ)
    (face_periodic_return hν he scale hm hl hb p η)

/-- Freeze the same three contractions for the reflected smooth test. -/
theorem packet_frozen_return {B L : ℝ} (hb : 0≤B) (p : 0≤L) (η : ℝ)
    (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (f : C(PacketPoint,ℂ)) (hf : MirrorOddSymbol f) :
    FrozenReturn (m:=m) hν he B L η
      (fun n H => bulkHessian H (packetHessian (wrappedWindow g n) f) B (η/n))
      (fun j x => slabSymbol (bulkFejer ν B η f j) x) := by
  refine shift_return_limit hν he hb p hm _ (bulkFejer ν B η f) ?_
    (packet_periodic_return hν he scale hm hb p η g hg f hf)
  intro j
  apply polynomial_blocks
  intro a
  unfold bulkFejer fejerPolynomial
  exact fejer_mode_position _ _ _ _

end
end SlabHeat3D
