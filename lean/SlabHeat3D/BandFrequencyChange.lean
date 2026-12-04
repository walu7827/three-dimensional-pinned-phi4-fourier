import SlabHeat3D.PhysicalSlitTrace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
namespace SlabHeat3D
open Complex Filter MeasureTheory Set
open scoped Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false

def bandFrequency (d θ : ℝ) := Real.sqrt (d+2-2*Real.cos θ)

theorem band_frequency_pos {d : ℝ} (hd : 0<d) (θ : ℝ) : 0<bandFrequency d θ :=
  Real.sqrt_pos.mpr (by linarith [Real.cos_le_one θ])

theorem band_frequency_sq {d : ℝ} (hd : 0<d) (θ : ℝ) :
    bandFrequency d θ ^ 2=d+2-2*Real.cos θ :=
  Real.sq_sqrt (by linarith [Real.cos_le_one θ])

theorem band_frequency_deriv {d : ℝ} (hd : 0<d) (θ : ℝ) :
    HasDerivAt (bandFrequency d) (Real.sin θ/bandFrequency d θ) θ := by
  have p : 0<d+2-2*Real.cos θ := by linarith [Real.cos_le_one θ]
  have e := ((hasDerivAt_const θ (d+2)).sub ((Real.hasDerivAt_cos θ).const_mul 2)).sqrt p.ne'
  convert e using 1
  simp only [bandFrequency,Pi.sub_apply]
  ring

theorem continuous_band_frequency (d : ℝ) : Continuous (bandFrequency d) := by
  unfold bandFrequency; fun_prop

/-- Change the positive and negative frequency halves together. The central
gap contributes zero. The vanishing endpoints allow closed intervals. -/
theorem fold_two_bands {d : ℝ} (hd : 0<d) {g A : ℝ → ℂ} (cg : Continuous g)
    (supp : ∀ y,g y≠0 → d<y^2 ∧ y^2<d+4)
    (ca : Continuous A)
    (pair : ∀ θ ∈ Icc 0 Real.pi,
      (Real.sin θ/bandFrequency d θ) • (g (bandFrequency d θ)+g (-bandFrequency d θ))=
        A θ+A (-θ)) :
    Integrable g ∧ (∫ y : ℝ,g y)=∫ θ in -Real.pi..Real.pi,A θ := by
  let a := Real.sqrt d
  let b := Real.sqrt (d+4)
  have ap : 0<a := Real.sqrt_pos.mpr hd
  have bp : 0<b := Real.sqrt_pos.mpr (by positivity)
  have aa : a^2=d := Real.sq_sqrt hd.le
  have bb : b^2=d+4 := Real.sq_sqrt (by positivity)
  have sub : Function.support g ⊆ Ioc (-b) b := by
    intro y hy
    have h := (supp y hy).2
    constructor <;> nlinarith
  have zero : (∫ y in -a..a,g y)=0 := by
    have eq : EqOn g (fun _ => 0) (uIcc (-a) a) := by
      rw [uIcc_of_le (neg_le_self ap.le)]
      intro y hy; by_contra h
      have lo := (supp y h).1
      nlinarith [hy.1,hy.2]
    rw [intervalIntegral.integral_congr eq]; simp
  refine ⟨cg.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
    isCompact_Icc (sub.trans Ioc_subset_Icc_self)),?_⟩
  have cut : (∫ y : ℝ,g y)=∫ y in a..b,g y+g (-y) := by
    rw [←intervalIntegral.integral_eq_integral_of_support_subset sub,
      intervalIntegral.integral_add (cg.intervalIntegrable _ _) (show IntervalIntegrable (fun y => g (-y)) volume a b from (cg.comp continuous_neg).intervalIntegrable a b),
      intervalIntegral.integral_comp_neg]
    have h := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
      (cg.intervalIntegrable (-b) (-a)) (cg.intervalIntegrable (-a) a)
    have k := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
      (cg.intervalIntegrable (-b) a) (cg.intervalIntegrable a b)
    rw [zero,add_zero] at h
    rw [←k,←h,add_comm]
  have dc : Continuous (fun θ => Real.sin θ/bandFrequency d θ) :=
    Real.continuous_sin.div (continuous_band_frequency d) (fun θ => (band_frequency_pos hd θ).ne')
  have sumc : Continuous (fun y => g y+g (-y)) := cg.add (cg.comp continuous_neg)
  have substEq := intervalIntegral.integral_deriv_smul_comp (a:=0) (b:=Real.pi)
    (fun θ _ => band_frequency_deriv hd θ) dc.continuousOn sumc
  have fa : bandFrequency d 0=a := by simp [bandFrequency,a]
  have fb : bandFrequency d Real.pi=b := by
    unfold bandFrequency; rw [Real.cos_pi,show d+2-2*(-1)=d+4 by ring]
  rw [fa,fb] at substEq
  have eq : EqOn (fun θ => (Real.sin θ/bandFrequency d θ) •
      ((fun y => g y+g (-y)) ∘ bandFrequency d) θ) (fun θ => A θ+A (-θ)) (uIcc 0 Real.pi) := by
    rw [uIcc_of_le Real.pi_pos.le]; exact pair
  rw [cut,←substEq,intervalIntegral.integral_congr eq,
    intervalIntegral.integral_add (ca.intervalIntegrable _ _) (show IntervalIntegrable (fun θ => A (-θ)) volume 0 Real.pi from (ca.comp continuous_neg).intervalIntegrable 0 Real.pi),
    intervalIntegral.integral_comp_neg,neg_zero,add_comm]
  exact intervalIntegral.integral_add_adjacent_intervals (ca.intervalIntegrable ..) (ca.intervalIntegrable ..)

end
end SlabHeat3D
