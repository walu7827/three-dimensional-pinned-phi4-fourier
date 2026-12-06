import SlabHeat3D.RecordDensity
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
open scoped FourierTransform Interval
open Real (sinc)

theorem unit_density_bound (x : ℝ) : recordDensity 1 x*(1+x^2)≤5 := by
  have p : 1≤2*π := by linarith [Real.two_le_pi]
  rw [recordDensity,one_mul,mul_assoc]
  exact (mul_le_mul_of_nonneg_left (sinc_square_bound x) (by positivity :
    0≤1/(2*π))).trans (mul_le_of_le_one_left (by norm_num)
      ((div_le_one (by positivity)).mpr p))

def phasePenalty (t T x : ℝ) := min 2 (|x/t| *T)

theorem phase_penalty_cont (t T : ℝ) : Continuous (phasePenalty t T) := by
  unfold phasePenalty
  fun_prop

theorem phase_penalty_nonneg (t : ℝ) {T : ℝ} (p : 0≤T) (x : ℝ) :
    0≤phasePenalty t T x := by unfold phasePenalty; positivity

def phaseDensity (t T x : ℝ) := recordDensity 1 x*phasePenalty t T x

theorem phase_density_integrable (t : ℝ) {T : ℝ} (p : 0≤T) :
    Integrable (phaseDensity t T) := by
  refine ((record_density_integrable zero_lt_one).mul_const 2).mono'
    (((record_density_cont 1).mul (phase_penalty_cont t T)).aestronglyMeasurable) ?_
  filter_upwards with x
  have a := record_density_nonneg zero_le_one x
  rw [phaseDensity,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg a (phase_penalty_nonneg t p x))]
  exact mul_le_mul_of_nonneg_left (min_le_left _ _) a

theorem phase_density_even (t T x : ℝ) : phaseDensity t T |x|=phaseDensity t T x := by
  rcases le_total 0 x with p|p
  · rw [abs_of_nonneg p]
  · simp [phaseDensity,phasePenalty,recordDensity,abs_of_nonpos p,neg_div,Real.sinc_neg]

theorem phase_density_low {t T x : ℝ} (ht : 0<t) (p : 0≤T) (hx : 0≤x) :
    phaseDensity t T x≤(10*T/t)*(1+x)⁻¹ := by
  have a := record_density_nonneg zero_le_one x
  have b : recordDensity 1 x*(x*(1+x))≤10 := by
    have d : x*(1+x)≤2*(1+x^2) := by nlinarith [sq_nonneg (x-1)]
    linarith only [mul_le_mul_of_nonneg_left d a,unit_density_bound x]
  refine (mul_le_mul_of_nonneg_left (min_le_right (2:ℝ) (|x/t| *T)) a).trans ?_
  rw [abs_of_nonneg (div_nonneg hx ht.le)]
  have e := mul_le_mul_of_nonneg_right b p
  field_simp
  linarith only [e]

theorem phase_density_high (t T : ℝ) {x : ℝ} (hx : 0<x) :
    phaseDensity t T x≤10*x^(-2:ℝ) := by
  have a := record_density_nonneg zero_le_one x
  refine (mul_le_mul_of_nonneg_left (min_le_left 2 _) a).trans ?_
  rw [Real.rpow_neg hx.le,Real.rpow_two,←div_eq_mul_inv,le_div_iff₀ (by positivity)]
  linarith only [unit_density_bound x,a]

end
end SlabHeat3D
