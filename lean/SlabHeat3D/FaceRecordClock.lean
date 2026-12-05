import SlabHeat3D.PhysicalSourceFrequency
import SlabHeat3D.RecordWeight
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Interval ContDiff Matrix SchwartzMap

/-- R11 (88) on the nonnegative axis. For positive h the factor
(h-a)₊ is h times the paper's tent. The negative extension is chosen
separately when constructing the Fourier density. -/
def faceRecordClock (n : ℕ) (z δ L a : ℝ) : ℂ :=
  ∫ h in δ..L,(((z*n)^2*Real.exp (-(z*n)*h)*max 0 (h-a):ℝ):ℂ)

theorem face_record_clock_cont (n : ℕ) (z δ L : ℝ) :
    Continuous (faceRecordClock n z δ L) := by
  unfold faceRecordClock
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  unfold Function.uncurry
  fun_prop

theorem face_record_clock_stop (n : ℕ) (z : ℝ) {δ L a : ℝ} (h : δ≤L) (ha : L≤a) :
    faceRecordClock n z δ L a=0 := by
  unfold faceRecordClock
  rw [intervalIntegral.integral_of_le h]
  refine (integral_congr_ae ?_).trans (integral_zero _ _)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  simp [max_eq_left (sub_nonpos.mpr (hr.2.trans ha))]

theorem face_record_clock_tent (n : ℕ) (z : ℝ) {δ L : ℝ} (hd : 0<δ) (h : δ≤L) (a : ℝ) :
    faceRecordClock n z δ L a=
      ∫ r in δ..L,((recordWeight (z*n) r*max 0 (1-a/r):ℝ):ℂ) := by
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le h] at hr
  have p := hd.trans_le hr.1
  have e : max 0 (r-a)=r*max 0 (1-a/r) := by
    rw [mul_max_of_nonneg _ _ p.le,mul_zero,mul_sub,mul_one,mul_div_cancel₀ _ p.ne']
  simp only [recordWeight,e]
  congr 1
  ring

end
end SlabHeat3D
