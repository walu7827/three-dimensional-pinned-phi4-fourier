import SlabHeat3D.PhysicalFlight
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Real Topology NNReal ENNReal ComplexConjugate SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "I" => Complex.I

/-- R6 (48). Integrating one moving envelope at one fixed layer costs
only the width divided by the absolute velocity. -/
theorem moving_row_integral {C w a v B : ℝ} (hc : 0≤C) (hw : 0<w) (hv : v≠0)
    {f : ℝ → ℂ} (h : ∀ t ∈ Set.Icc 0 B,‖f t‖≤C/Real.sqrt w/(1+|a-v*t|/w)^2) :
    (∫ t in Set.Icc 0 B,‖f t‖)≤(C*π/|v|)*Real.sqrt w := by
  let g := fun x : ℝ => (1+x^2)⁻¹
  let b := -v/w
  have bn : b≠0 := div_ne_zero (neg_ne_zero.mpr hv) hw.ne'
  have gi : Integrable (fun t => g (a/w+b*t)) :=
    (integrable_inv_one_add_sq.comp_add_left (a/w)).comp_mul_left' bn
  have hi := gi.const_mul (C/Real.sqrt w)
  have gi0 (t : ℝ) : 0≤C/Real.sqrt w*g (a/w+b*t) := by unfold g; positivity
  calc
    _ ≤ ∫ t in Set.Icc 0 B,C/Real.sqrt w*g (a/w+b*t) := by
      apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hi.integrableOn
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      refine (h t ht).trans ?_
      rw [show a/w+b*t=(a-v*t)/w by unfold b; ring]
      unfold g
      rw [←div_eq_mul_inv,show |a-v*t|/w=|(a-v*t)/w| by rw [abs_div,abs_of_pos hw]]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      nlinarith [sq_abs ((a-v*t)/w),abs_nonneg ((a-v*t)/w)]
    _ ≤ ∫ t,C/Real.sqrt w*g (a/w+b*t) :=
      setIntegral_le_integral hi (ae_of_all _ gi0)
    _ = _ := by
      rw [integral_const_mul,Measure.integral_comp_mul_left (fun y => g (a/w+y)) b,
        integral_add_left_eq_self,show (∫ x,g x)=π from integral_univ_inv_one_add_sq,
        smul_eq_mul,abs_inv,show |b|=|v|/w by unfold b; rw [abs_div,abs_neg,abs_of_pos hw]]
      have p := Real.sqrt_pos.mpr hw
      have z := abs_pos.mpr hv
      field_simp
      nlinarith [Real.sq_sqrt hw.le]

end
end SlabHeat3D
