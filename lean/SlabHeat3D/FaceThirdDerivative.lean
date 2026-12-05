import SlabHeat3D.FaceClockTransform
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Interval ContDiff FourierTransform

/-- R11 (88). These are the two endpoint masses, the differentiated
density on (δ,L), and the smooth term on the negative axis. -/
theorem face_third_identity (n : ℕ) (z η : ℝ) {δ L : ℝ} (hd : 0<δ) (hl : δ≤L) :
    let a := z*n
    (((-η:ℝ):ℂ)*Complex.I)^3*(∫ x,portPhase (-η) x*faceExtension n z δ L x)=
      (portPhase (-η) L*faceKnot a L-portPhase (-η) δ*faceKnot a δ-
        faceOsc η δ L (fun h => -(a:ℂ)*faceKnot a h))-
      ∫ h in δ..L,faceKnot a h*faceOsc η (-3) h (iteratedDeriv 3 (faceRamp h)) := by
  intro a
  rw [face_clock_transform n z η hd hl,
    ←face_osc_parts η δ L (face_knot_deriv a) (continuous_const.mul (face_knot_cont a)),
    ←intervalIntegral.integral_const_mul,faceOsc,←intervalIntegral.integral_const_mul,
    ←intervalIntegral.integral_sub]
  rotate_left
  · exact (continuous_const.mul ((phase_cont (-η)).mul (face_knot_cont a))).intervalIntegrable ..
  · exact ((face_knot_cont a).mul (face_ramp_osc_cont 3 η)).intervalIntegrable ..
  apply intervalIntegral.integral_congr
  intro h hh
  rw [uIcc_of_le hl] at hh
  have q := face_ramp_parts η (hd.le.trans hh.1)
  dsimp only [a]
  linear_combination faceKnot (z*n) h*q

end
end SlabHeat3D
