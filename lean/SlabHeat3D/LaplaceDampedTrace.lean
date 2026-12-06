import SlabHeat3D.NativeHartreeEnergy
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
namespace SlabHeat3D
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section

def laplaceWeight (z : ℂ) (t : ℝ) := Complex.exp (-z*(t:ℂ))
def timeLaplace (z : ℂ) (q : ℝ → ℂ) := ∫ t in Ioi (0:ℝ),laplaceWeight z t*q t

theorem laplace_weight_derivative (z : ℂ) (t : ℝ) :
    HasDerivAt (laplaceWeight z) (-z*laplaceWeight z t) t := by
  have h : HasDerivAt (fun s : ℝ => -z*(s:ℂ)) (-z) t := by simpa using Complex.ofRealCLM.hasDerivAt.const_mul (-z) (x:=t)
  change HasDerivAt (fun s : ℝ => Complex.exp (-z*(s:ℂ))) _ t
  simpa [laplaceWeight,mul_comm] using h.cexp

theorem laplace_weight_norm (z : ℂ) (t : ℝ) : ‖laplaceWeight z t‖=Real.exp (-z.re*t) := by
  simp [laplaceWeight,Complex.norm_exp]

theorem laplace_integrable_of_bounded {z : ℂ} (hz : 0<z.re) {q : ℝ → ℂ}
    (hc : Continuous q) {B : ℝ} (hb : ∀ t,0≤t → ‖q t‖≤B) :
    IntegrableOn (fun t => laplaceWeight z t*q t) (Ioi (0:ℝ)) := by
  have hw := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz) 0).mul_const B
  apply hw.mono' ((show Continuous (fun t => laplaceWeight z t*q t) by unfold laplaceWeight; fun_prop).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a:= (0:ℝ)))] with t ht
  rw [norm_mul,laplace_weight_norm]
  exact mul_le_mul_of_nonneg_left (hb _ ht.le) (Real.exp_pos _).le

theorem laplace_weighted_tendsto {z : ℂ} (hz : 0<z.re) {q : ℝ → ℂ} {B : ℝ}
    (hb : ∀ t,0≤t → ‖q t‖≤B) : Tendsto (fun t => laplaceWeight z t*q t) atTop (𝓝 0) := by
  have ew : Tendsto (laplaceWeight z) atTop (𝓝 0) := by
    unfold laplaceWeight; simpa [Complex.tendsto_exp_nhds_zero_iff] using
      (tendsto_const_nhds.neg_mul_atTop (neg_lt_zero.mpr hz) tendsto_id : Tendsto (fun t : ℝ => -z.re*t) atTop atBot)
  apply squeeze_zero_norm' _ (by simpa using (tendsto_zero_iff_norm_tendsto_zero.mp ew).mul_const B)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hb t ht) (norm_nonneg _)

theorem finite_laplace_tendsto {z : ℂ} (hz : 0<z.re) {q : ℝ → ℂ} (hc : Continuous q)
    {B : ℝ} (hb : ∀ t,0≤t → ‖q t‖≤B) :
    Tendsto (fun S : ℝ => ∫ t in (0:ℝ)..S, laplaceWeight z t*q t) atTop (𝓝 (timeLaplace z q)) :=
  intervalIntegral_tendsto_integral_Ioi 0 (laplace_integrable_of_bounded hz hc hb) tendsto_id

end
end SlabHeat3D
