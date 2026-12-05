import SlabHeat3D.FaceSourceFrequency
import SlabHeat3D.TriangleGenerator
import SlabHeat3D.AngularSchwartz
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Interval ContDiff FourierTransform

/-- Fixed negative-axis cutoff in R11 (88). It is one from -1 onwards. -/
def faceCut (x : ℝ) : ℂ := Real.smoothTransition (x+2)

/-- Smooth part of the ramp, used only for x ≤ h. -/
def faceRamp (h x : ℝ) := (h:ℂ)*faceCut x-(x:ℂ)*faceCut x

theorem face_cut_smooth (j : ℕ) : ContDiff ℝ j faceCut :=
  Complex.ofRealCLM.contDiff.comp
    (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const))

theorem face_cut_one {x : ℝ} (hx : -1≤x) : faceCut x=1 := by
  simp [faceCut,Real.smoothTransition.one_of_one_le (by linarith : 1≤x+2)]

theorem face_cut_zero {x : ℝ} (hx : x≤-2) : faceCut x=0 := by
  simp [faceCut,Real.smoothTransition.zero_of_nonpos (by linarith : x+2≤0)]

theorem face_ramp_smooth (h : ℝ) (j : ℕ) : ContDiff ℝ j (faceRamp h) :=
  (contDiff_const.mul (face_cut_smooth j)).sub
    (Complex.ofRealCLM.contDiff.mul (face_cut_smooth j))

theorem face_ramp_joint (j : ℕ) :
    Continuous (fun p : ℝ × ℝ => iteratedDeriv j (faceRamp p.1) p.2) := by
  let g := fun x : ℝ => (x:ℂ)*faceCut x
  have cg : ContDiff ℝ j g := Complex.ofRealCLM.contDiff.mul (face_cut_smooth j)
  have e (h x : ℝ) : iteratedDeriv j (faceRamp h) x=
      (h:ℂ)*iteratedDeriv j faceCut x-iteratedDeriv j g x := by
    change iteratedDeriv j ((fun y => (h:ℂ)*faceCut y)-g) x=_
    rw [iteratedDeriv_sub (contDiff_const.mul (face_cut_smooth j)).contDiffAt cg.contDiffAt,
      iteratedDeriv_const_mul _ (face_cut_smooth j).contDiffAt]
  simp_rw [e]
  exact ((Complex.continuous_ofReal.comp continuous_fst).mul
    (((face_cut_smooth j).continuous_iteratedDeriv j le_rfl).comp continuous_snd)).sub
      ((cg.continuous_iteratedDeriv j le_rfl).comp continuous_snd)

theorem face_ramp_endpoints {h : ℝ} (hh : 0≤h) :
    faceRamp h (-3)=0 ∧ deriv (faceRamp h) (-3)=0 ∧ deriv (deriv (faceRamp h)) (-3)=0 ∧
    faceRamp h h=0 ∧ deriv (faceRamp h) h= -1 ∧ deriv (deriv (faceRamp h)) h=0 := by
  have a : faceRamp h =ᶠ[𝓝 (-3)] fun _ => 0 := by
    filter_upwards [Iio_mem_nhds (show (-3:ℝ)< -2 by norm_num)] with x hx
    simp [faceRamp,face_cut_zero (le_of_lt hx)]
  have b : faceRamp h =ᶠ[𝓝 h] fun x => (h:ℂ)-(x:ℂ) := by
    filter_upwards [Ioi_mem_nhds (show -1<h by linarith)] with x hx
    simp [faceRamp,face_cut_one (le_of_lt hx)]
  have d : deriv (fun x : ℝ => (h:ℂ)-(x:ℂ))=fun _ => -1 := by
    funext x
    simpa using (((hasDerivAt_const x h).sub (hasDerivAt_id' x)).ofReal_comp.deriv)
  rw [a.eq_of_nhds,a.deriv_eq,a.deriv.deriv_eq,b.eq_of_nhds,b.deriv_eq,b.deriv.deriv_eq,d]
  simp

end
end SlabHeat3D
