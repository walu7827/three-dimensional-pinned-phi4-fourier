import SlabHeat3D.PhaseAverage
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
open scoped FourierTransform Interval
open Real (sinc)

def recordWeight (z t : ℝ) := z^2*t*Real.exp (-z*t)

theorem record_weight_cont (z : ℝ) : Continuous (recordWeight z) := by
  unfold recordWeight
  fun_prop

theorem record_weight_mass {z a b : ℝ} (hz : 0<z) (hb : 0≤b) :
    (∫ t in a..b,recordWeight z t)≤1 := by
  have e : recordWeight z=fun t => z*middleWeight (z*t) := by
    funext t
    unfold recordWeight middleWeight
    rw [neg_mul]
    ring
  rw [e,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left middleWeight hz.ne',smul_eq_mul,←mul_assoc,
    mul_inv_cancel₀ hz.ne',one_mul]
  exact middle_mass_le (mul_nonneg hz.le hb)

theorem record_weight_control {z a b R : ℝ} (hz : 0<z) (ha : 0≤a) (hab : a≤b)
    (p : 0≤R) {f : ℝ → ℂ} (m : Measurable f) (h : ∀ t ∈ Set.Icc a b,‖f t‖≤R) :
    IntervalIntegrable (fun t => (recordWeight z t:ℂ)*f t) volume a b ∧
    ‖∫ t in a..b,(recordWeight z t:ℂ)*f t‖≤R := by
  have c := record_weight_cont z
  have e (t) (ht : t ∈ Set.Icc a b) :
      ‖(recordWeight z t:ℂ)*f t‖≤recordWeight z t*R := by
    have k := ha.trans ht.1
    have q : 0≤recordWeight z t := by unfold recordWeight; positivity
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg q]
    exact mul_le_mul_of_nonneg_left (h t ht) q
  have d := interval_control hab (f:=fun t => (recordWeight z t:ℂ)*f t)
    ((Complex.continuous_ofReal.measurable.comp c.measurable).mul m)
    (g:=fun t => recordWeight z t*R) (c.mul continuous_const) e
  refine ⟨d.1,d.2.trans ?_⟩
  rw [intervalIntegral.integral_mul_const]
  exact mul_le_of_le_one_left p (record_weight_mass hz (ha.trans hab))

def frequencyMean (f : ℝ → ℝ → ℂ) (t : ℝ) := ∫ l,f t l ∂recordFrequency 1

theorem frequency_mean_measurable {f : ℝ → ℝ → ℂ} (h : Measurable (Function.uncurry f)) :
    Measurable (frequencyMean f) := by
  letI := record_probability zero_lt_one
  exact measurable_slice _ h

def recordAverage (z a b : ℝ) (f : ℝ → ℝ → ℂ) :=
  ∫ t in a..b,(recordWeight z t:ℂ)*frequencyMean f t

def RecordIntegrable (z a b : ℝ) (f : ℝ → ℝ → ℂ) : Prop :=
  (∀ t ∈ Set.Icc a b,Integrable (f t) (recordFrequency 1)) ∧
  IntervalIntegrable (fun t => (recordWeight z t:ℂ)*frequencyMean f t) volume a b

end
end SlabHeat3D
