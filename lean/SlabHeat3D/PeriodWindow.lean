import SlabHeat3D.NonstationaryDecay
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion
open Set

def periodWindow (a x : ℝ) : ℂ :=
  (Real.smoothTransition (x-a)-Real.smoothTransition (x-a-2*π) : ℝ)

theorem window_smooth (a : ℝ) : ContDiff ℝ 3 (periodWindow a) := by
  have s : ContDiff ℝ 3 Real.smoothTransition := Real.smoothTransition.contDiff
  exact Complex.ofRealCLM.contDiff.comp
    ((s.comp (contDiff_id.sub contDiff_const)).sub
      (s.comp ((contDiff_id.sub contDiff_const).sub contDiff_const)))

theorem window_out {a x : ℝ} (h : x ∉ Icc a (a+2*π+2*π)) : periodWindow a x=0 := by
  have p := Real.two_le_pi
  unfold periodWindow
  rcases lt_or_ge x a with l|l
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith : x-a≤0),
      Real.smoothTransition.zero_of_nonpos (by linarith : x-a-2*π≤0),sub_self,Complex.ofReal_zero]
  have r := lt_of_not_ge (fun k => h ⟨l,k⟩)
  rw [Real.smoothTransition.one_of_one_le (by linarith : 1≤x-a),
    Real.smoothTransition.one_of_one_le (by linarith : 1≤x-a-2*π),sub_self,Complex.ofReal_zero]

theorem window_compact (a : ℝ) : HasCompactSupport (periodWindow a) := by
  apply isCompact_Icc (a := a) (b := a+2*π+2*π) |>.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ isClosed_Icc
  intro x hx
  exact by_contra fun k => hx (window_out k)

theorem window_pair {a x : ℝ} (h : x ∈ Icc a (a+2*π)) :
    periodWindow a x+periodWindow a (x+2*π)=1 := by
  obtain ⟨l,r⟩ := h
  unfold periodWindow
  rw [Real.smoothTransition.zero_of_nonpos (by linarith : x-a-2*π≤0),
    Real.smoothTransition.one_of_one_le (by linarith [Real.two_le_pi] : 1≤x+2*π-a),
    show x+2*π-a-2*π=x-a by ring]
  push_cast
  ring

theorem periodic_line (a : ℝ) {f : ℝ → ℂ} (c : Continuous f)
    (per : Function.Periodic f (2*π)) :
    angleMean a (a+2*π) f=((2:ℂ)*π)⁻¹*(∫ x, f x*periodWindow a x) := by
  let g := fun x => f x*periodWindow a x
  have s : Continuous g := c.mul (window_smooth a).continuous
  have p : a≤a+2*π := by linarith [Real.pi_pos]
  have q : a≤a+2*π+2*π := by linarith [Real.pi_pos]
  have out (x) (hx : x ∉ Icc a (a+2*π+2*π)) : g x=0 := by simp [g,window_out hx]
  unfold angleMean
  congr 1
  change _=∫ x, g x
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero out,integral_Icc_eq_integral_Ioc,
    ←intervalIntegral.integral_of_le q,
    ←intervalIntegral.integral_add_adjacent_intervals (s.intervalIntegrable a (a+2*π)) (s.intervalIntegrable _ _),
    ←intervalIntegral.integral_comp_add_right g (2*π) (a := a) (b := a+2*π),
    ←intervalIntegral.integral_add (s.intervalIntegrable _ _)
      ((show Continuous (fun x => g (x+2*π)) from s.comp (continuous_id.add continuous_const)).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le p] at hx
  change f x=g x+g (x+2*π)
  unfold g
  rw [per x,←mul_add,window_pair hx,mul_one]
end Dispersion

end
end SlabHeat3D
