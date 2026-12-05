import SlabHeat3D.PhaseDensity
import SlabHeat3D.RecordFourier
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
open scoped FourierTransform Interval
open Real (sinc)

theorem phase_penalty_integrable (t : ℝ) {T : ℝ} (p : 0≤T) :
    Integrable (phasePenalty t T) (recordFrequency 1) := by
  letI := record_probability zero_lt_one
  refine (integrable_const (2:ℝ)).mono' (phase_penalty_cont t T).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (phase_penalty_nonneg t p x)]
  exact min_le_left _ _

private theorem low_integral {t T r : ℝ} (ht : 0<t) (p : 0≤T) (hr : 0<r) :
    (∫ x in Set.Ioc 0 r,phaseDensity t T x)≤10*T/t*Real.log (1+r) := by
  have c : ContinuousOn (fun x : ℝ => (1+x)⁻¹) (uIcc 0 r) := by
    rw [uIcc_of_le hr.le]
    exact (continuousOn_const.add continuousOn_id).inv₀ fun x hx => by
      change (1:ℝ)+x≠0
      linarith only [hx.1]
  have i := (phase_density_integrable t p).intervalIntegrable (a:=0) (b:=r)
  rw [←intervalIntegral.integral_of_le hr.le]
  refine (intervalIntegral.integral_mono_on hr.le i
    (g:=fun x => 10*T/t*(1+x)⁻¹) ((continuousOn_const.mul c).intervalIntegrable)
    (fun x hx => phase_density_low ht p hx.1)).trans_eq ?_
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_add_left (fun x : ℝ => x⁻¹) 1,add_zero,
    integral_inv (by rw [uIcc_of_le (by linarith : (1:ℝ)≤1+r)]; intro h; linarith only [h.1]),
    div_one]

private theorem high_integral (t : ℝ) {T r : ℝ} (p : 0≤T) (hr : 0<r) :
    (∫ x in Set.Ioi r,phaseDensity t T x)≤10/r := by
  have i := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ)< -1) hr
  refine (setIntegral_mono_on (phase_density_integrable t p).integrableOn (i.const_mul 10)
    measurableSet_Ioi (fun x hx => phase_density_high t T (hr.trans hx))).trans_eq ?_
  rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num : (-2:ℝ)< -1) hr]
  norm_num
  rw [Real.rpow_neg hr.le,Real.rpow_one]
  ring

/-- Split the even density at the board scale. The linear phase cost
is integrated only on the central interval. -/
theorem phase_average_split {t T r : ℝ} (ht : 0<t) (p : 0≤T) (hr : 0<r) :
    (∫ x,phasePenalty t T x ∂recordFrequency 1)≤
      2*(10*T/t*Real.log (1+r)+10/r) := by
  rw [record_frequency_integral zero_lt_one]
  change (∫ x,phaseDensity t T x)≤_
  have e := integral_comp_abs (f:=phaseDensity t T)
  simp_rw [phase_density_even t T] at e
  have dis : Disjoint (Set.Ioc 0 r) (Set.Ioi r) :=
    Set.disjoint_left.mpr fun _ hx hy => (not_lt_of_ge hx.2) hy
  have i := phase_density_integrable t p
  rw [e,←Ioc_union_Ioi_eq_Ioi hr.le,setIntegral_union dis measurableSet_Ioi
    i.integrableOn i.integrableOn]
  exact mul_le_mul_of_nonneg_left (add_le_add (low_integral ht p hr)
    (high_integral t p hr)) (by norm_num)

/-- R5 (42), uniformly for t in the physical middle window. -/
theorem phase_average {δ n t T : ℝ} (hd : 0<δ) (hn : 0<n) (ht : δ*n≤t) (hT : 1≤T) :
    (∫ l,phasePenalty t T l ∂recordFrequency 1)≤
      (20/δ+40)*(T/n*Real.log (2+n)) := by
  have p := zero_le_one.trans hT
  have a := (mul_pos hd hn).trans_le ht
  have b : 1/2≤Real.log (2+n) := by
    have e := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    exact (show (1:ℝ)/2≤Real.log 2 by linarith).trans
      (Real.log_le_log (by norm_num) (by linarith))
  have k := Real.log_le_log (by positivity : 0<1+n) (by linarith : 1+n≤2+n)
  have d : 10*T/t*Real.log (1+n)≤10*T/(δ*n)*Real.log (2+n) :=
    mul_le_mul (div_le_div_of_nonneg_left (by positivity) (mul_pos hd hn) ht) k
      (Real.log_nonneg (by linarith)) (by positivity)
  have v : 10/n≤20*T/n*Real.log (2+n) := by
    have q := mul_le_mul hT b (by norm_num) p
    field_simp
    linarith only [q]
  refine (phase_average_split a p hn).trans ?_
  exact (mul_le_mul_of_nonneg_left (add_le_add d v) (by norm_num : (0:ℝ)≤2)).trans_eq
    (by field_simp; ring)

end
end SlabHeat3D
