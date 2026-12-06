import SlabHeat3D.FaceRamp
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Interval ContDiff FourierTransform

/-- The affine continuation is already built into (h-x)₊ for x < δ.
The fixed cutoff leaves all observed times unchanged. -/
def faceExtension (n : ℕ) (z δ L x : ℝ) := faceCut x*faceRecordClock n z δ L x

theorem face_extension_agrees (n : ℕ) (z δ L : ℝ) {x : ℝ} (hx : 0≤x) :
    faceExtension n z δ L x=faceRecordClock n z δ L x := by
  rw [faceExtension,face_cut_one (by linarith),one_mul]

theorem face_extension_cont (n : ℕ) (z δ L : ℝ) :
    Continuous (faceExtension n z δ L) :=
  (face_cut_smooth 0).continuous.mul (face_record_clock_cont n z δ L)

theorem face_extension_out (n : ℕ) (z : ℝ) {δ L : ℝ} (hl : δ≤L)
    {x : ℝ} (h : x ∉ Ioc (-3) L) : faceExtension n z δ L x=0 := by
  unfold faceExtension
  by_cases p : -3<x
  · rw [face_record_clock_stop n z hl (le_of_not_ge fun v => h ⟨p,v⟩),mul_zero]
  · rw [face_cut_zero (by linarith),zero_mul]

theorem face_extension_integrable (n : ℕ) (z : ℝ) {δ L : ℝ} (hl : δ≤L) :
    Integrable (faceExtension n z δ L) :=
  (face_extension_cont n z δ L).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=-3) (b:=L))
      (fun _ h => Ioc_subset_Icc_self (of_not_not fun p => h (face_extension_out n z hl p))))

/-- Density of the positive-axis second derivative on (δ,L). -/
def faceKnot (a h : ℝ) : ℂ := ((a^2*Real.exp (-a*h):ℝ):ℂ)

theorem face_knot_deriv (a h : ℝ) :
    HasDerivAt (faceKnot a) (-(a:ℂ)*faceKnot a h) h := by
  apply (((((hasDerivAt_id' h).const_mul (-a)).exp).const_mul (a^2)).ofReal_comp).congr_deriv
  unfold faceKnot
  push_cast
  ring

theorem face_knot_cont (a : ℝ) : Continuous (faceKnot a) :=
  continuous_iff_continuousAt.mpr fun x => (face_knot_deriv a x).continuousAt

end
end SlabHeat3D
