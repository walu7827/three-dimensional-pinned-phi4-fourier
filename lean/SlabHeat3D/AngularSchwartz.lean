import SlabHeat3D.FrameEnvelope
import SlabHeat3D.TentInversion
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped ContDiff SchwartzMap FourierTransform Interval

/-- R13 uses exp(i η a). Mathlib uses cycles per unit time, so both
the argument and the density must be rescaled. -/
def angularSchwartz (k : 𝓢(ℝ,ℂ)) : 𝓢(ℝ,ℂ) :=
  let e := (LinearEquiv.smulOfNeZero ℝ ℝ (2*π)⁻¹ (by positivity)).toContinuousLinearEquiv
  ((2*π)⁻¹:ℝ) • SchwartzMap.compCLMOfContinuousLinearEquiv ℝ e (𝓕 k)

theorem angular_schwartz_apply (k : 𝓢(ℝ,ℂ)) (η : ℝ) :
    angularSchwartz k η=((2*π)⁻¹:ℝ) • (𝓕 k) ((2*π)⁻¹*η) := rfl

theorem angular_schwartz_inversion (k : 𝓢(ℝ,ℂ)) (a : ℝ) :
    (∫ η,angularSchwartz k η*portPhase η a)=k a := by
  have p : 0<2*π := by positivity
  have h := k.integrable.fourierInv_fourier_eq (𝓕 k).integrable (k.continuous.continuousAt (x:=a))
  rw [Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq_integral_exp_smul] at h
  let f := fun w : ℝ => (𝓕 k) w*portPhase (2*π*w) a
  have e : (∫ w,f w)=k a := by
    refine (integral_congr_ae ?_).trans h
    filter_upwards with w
    simp only [f,portPhase,smul_eq_mul,SchwartzMap.fourier_coe,
      show -2*π*w* -a=2*π*w*a by ring]
    exact mul_comm _ _
  calc
    _ = (2*π)⁻¹ • (∫ η,f ((2*π)⁻¹*η)) := by
      rw [←integral_smul]
      apply integral_congr_ae
      filter_upwards with η
      rw [angular_schwartz_apply,smul_mul_assoc]
      simp only [f,←mul_assoc,mul_inv_cancel₀ p.ne',one_mul]
    _ = _ := by
      rw [Measure.integral_comp_mul_left f,inv_inv,abs_of_pos p,inv_smul_smul₀ p.ne',e]

end
end SlabHeat3D
