import SlabHeat3D.NativeInnerComparison
import SlabHeat3D.RecordTimes
import SlabHeat3D.MiddleWeight
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
open scoped FourierTransform Interval
open Real (pi sinc)

/-- R3 (17) in the unit record variable. -/
def unitTent (x : ℝ) : ℂ := (recordTent 1 x:ℂ)

theorem unit_tent_cont : Continuous unitTent := by
  unfold unitTent recordTent
  fun_prop

private theorem tent_support : Function.support unitTent ⊆ Set.Ioc (-1) 1 := by
  intro x hx
  have a : |x|<1 := by
    by_contra! h
    exact hx (by simp [unitTent,recordTent,max_eq_left (sub_nonpos.mpr h)])
  exact ⟨(abs_lt.mp a).1,(abs_lt.mp a).2.le⟩

theorem unit_tent_integrable : Integrable unitTent :=
  unit_tent_cont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      (tent_support.trans Set.Ioc_subset_Icc_self))

private def prim (w a x : ℝ) :=
  (((1+(a:ℂ)*x)*(w*Complex.I)-a)*portPhase w x)

private theorem side (w a l r : ℝ) (h : ∀ x ∈ Set.uIcc l r,unitTent x=1+(a:ℂ)*x) :
    ((w:ℂ)*Complex.I)^2*(∫ x in l..r,portPhase w x*unitTent x)=
      prim w a r-prim w a l := by
  have d (x : ℝ) : HasDerivAt (prim w a)
      (((w:ℂ)*Complex.I)^2*(portPhase w x*(1+(a:ℂ)*x))) x := by
    apply ((((((hasDerivAt_id' x).ofReal_comp.const_mul (a:ℂ)).const_add 1).mul_const
      ((w:ℂ)*Complex.I)).sub_const (a:ℂ)).mul (port_phase_deriv w x)).congr_deriv
    simp only [Complex.ofReal_one]
    ring
  rw [←intervalIntegral.integral_const_mul]
  refine (intervalIntegral.integral_congr (g:=fun x =>
    ((w:ℂ)*Complex.I)^2*(portPhase w x*(1+(a:ℂ)*x))) (fun x hx => by rw [h x hx])).trans ?_
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => d x)
    ((by have := port_phase_cont w; fun_prop : Continuous (fun x =>
      ((w:ℂ)*Complex.I)^2*(portPhase w x*(1+(a:ℂ)*x)))).intervalIntegrable _ _)

private theorem endpoints (w : ℝ) :
    (prim w 1 0-prim w 1 (-1))+(prim w (-1) 1-prim w (-1) 0)=
      -4*(Real.sin (w/2):ℂ)^2 := by
  have e : Real.cos w=1-2*Real.sin (w/2)^2 := by
    rw [Real.sin_sq]
    have a := Real.cos_two_mul (w/2)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ)≠0)] at a
    linarith
  have h : Complex.exp (-((w:ℂ)*Complex.I))=
      Complex.cos w-Complex.sin w*Complex.I := by
    rw [←neg_mul,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg]
    ring
  simp [prim,portPhase,Complex.exp_mul_I,h,←Complex.ofReal_cos,e]
  ring

theorem tent_transform_nonzero (w : ℝ) (hw : w≠0) :
    (∫ x,portPhase w x*unitTent x)=(sinc (w/2):ℂ)^2 := by
  have a := side w 1 (-1) 0 (by
    intro x hx
    rw [uIcc_of_le (by norm_num : (-1:ℝ)≤0)] at hx
    simp [unitTent,recordTent,abs_of_nonpos hx.2,max_eq_right (by linarith [hx.1] : 0≤1+x)])
  have b := side w (-1) 0 1 (by
    intro x hx
    rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)] at hx
    simp [unitTent,recordTent,abs_of_nonneg hx.1,max_eq_right (sub_nonneg.mpr hx.2)]
    ring)
  have c (l r) : IntervalIntegrable (fun x => portPhase w x*unitTent x) volume l r :=
    ((port_phase_cont w).mul unit_tent_cont).intervalIntegrable _ _
  have s : Function.support (fun x => portPhase w x*unitTent x) ⊆ Set.Ioc (-1) 1 := by
    intro x hx
    exact tent_support (show unitTent x≠0 from fun z => hx (by simp [z]))
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero
    (s:=Set.Ioc (-1) 1) (fun x hx => not_ne_iff.mp (mt (@s x) hx)),
    ←intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤1),
    ←intervalIntegral.integral_add_adjacent_intervals (c (-1) 0) (c 0 1),Real.sinc_of_ne_zero
      (div_ne_zero hw (by norm_num))]
  apply mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero (Complex.ofReal_ne_zero.mpr hw) Complex.I_ne_zero))
  rw [mul_add,a,b,endpoints,mul_pow,Complex.I_sq]
  push_cast
  have z := Complex.ofReal_ne_zero.mpr hw
  field_simp
  ring

end
end SlabHeat3D
