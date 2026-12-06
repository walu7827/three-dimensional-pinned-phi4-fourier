import SlabHeat3D.FaceExtension
import SlabHeat3D.FaceRampParts
import SlabHeat3D.RectangleParts
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Interval ContDiff FourierTransform

/-- Integrate the smooth ramp only up to its own corner. -/
theorem face_clock_transform (n : ℕ) (z η : ℝ) {δ L : ℝ} (hd : 0<δ) (hl : δ≤L) :
    (∫ x,portPhase (-η) x*faceExtension n z δ L x)=
      ∫ h in δ..L,faceKnot (z*n) h*faceOsc η (-3) h (faceRamp h) := by
  have l : -3≤L := by linarith
  let g := fun x h => portPhase (-η) x*(faceCut x*(faceKnot (z*n) h*(max 0 (h-x):ℝ)))
  have c : Continuous (Function.uncurry g) :=
    ((phase_cont _).comp continuous_fst).mul
      (((face_cut_smooth 0).continuous.comp continuous_fst).mul
        (((face_knot_cont _).comp continuous_snd).mul
          (Complex.continuous_ofReal.comp (continuous_const.max (continuous_snd.sub continuous_fst)))))
  have e (x) : portPhase (-η) x*faceExtension n z δ L x=∫ h in δ..L,g x h := by
    simp only [faceExtension,faceRecordClock,g,faceKnot,Complex.ofReal_mul,intervalIntegral.integral_const_mul]
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Ioc (-3) L)
    (fun x h => by rw [face_extension_out n z hl h,mul_zero]),
    ←intervalIntegral.integral_of_le l]
  simp_rw [e]
  rw [(Dispersion.closed_rectangle_fubini l hl c.continuousOn).2]
  apply intervalIntegral.integral_congr
  intro h hh
  rw [uIcc_of_le hl] at hh
  have b : -3≤h := by linarith [hh.1]
  have q : (∫ x in Ioc (-3) L,g x h)=∫ x in Ioc (-3) h,g x h := by
    apply setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioc
      (Ioc_subset_Ioc le_rfl hh.2)
    intro x hx
    have v : h≤x := le_of_not_ge fun a => hx.2 ⟨hx.1.1,a⟩
    simp [g,max_eq_left (sub_nonpos.mpr v)]
  dsimp only
  rw [intervalIntegral.integral_of_le l,q,←intervalIntegral.integral_of_le b,faceOsc,
    ←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le b] at hx
  simp only [g,faceRamp,max_eq_right (sub_nonneg.mpr hx.2),Complex.ofReal_sub]
  ring

end
end SlabHeat3D
