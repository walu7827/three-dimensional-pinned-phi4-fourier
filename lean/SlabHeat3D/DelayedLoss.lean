import SlabHeat3D.BubbleTriangle
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open Set Filter

/-- A nonnegative loss with a nonnegative primitive energy. The shift
is paid from the same initial energy for every delay. -/
theorem delayed_loss {E f : ℝ → ℝ} (c : Continuous f) (p : ∀ t, 0≤f t)
    (q : ∀ t, 0≤E t) (d : ∀ t, HasDerivAt E (-2*f t) t)
    {r : ℝ} (hr : 0≤r) :
    IntegrableOn (fun t => f (t+r)) (Ioi 0) ∧
      (∫ t in Ioi (0:ℝ), f (t+r))≤E 0/2 := by
  have mono := antitone_of_deriv_nonpos (fun t => (d t).differentiableAt) (fun t => by
    rw [(d t).deriv]; linarith only [p t])
  have s : Continuous (fun t => f (t+r)) := c.comp (continuous_id.add continuous_const)
  have bound (b : ℝ) : (∫ t in (0:ℝ)..b, f (t+r))≤E 0/2 := by
    rw [intervalIntegral.integral_comp_add_right,zero_add]
    have k := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := E) (f' := fun t => -2*f t) (a := r) (b := b+r)
      (fun t _ => d t) ((continuous_const.mul c).intervalIntegrable _ _)
    rw [intervalIntegral.integral_const_mul] at k
    linarith only [k,q (b+r),mono hr]
  have i : IntegrableOn (fun t => f (t+r)) (Ioi 0) := by
    apply integrableOn_Ioi_of_intervalIntegral_norm_bounded (E 0/2) 0
      (fun b => s.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (tendsto_id : Tendsto id atTop (atTop : Filter ℝ))
    apply Eventually.of_forall
    intro b
    simp only [Real.norm_eq_abs,abs_of_nonneg (p _),id_eq]
    exact bound b
  exact ⟨i,le_of_tendsto (intervalIntegral_tendsto_integral_Ioi 0 i tendsto_id)
    (Eventually.of_forall bound)⟩

theorem leg_mass_derivative {Z : Type*} [Fintype Z] {f : ℝ → Z → ℝ} {t : ℝ} {v : Z → ℝ}
    (h : HasDerivAt f v t) : HasDerivAt (fun s => legMass (f s)) (2*(f t ⬝ᵥ v)) t := by
  have coord (j : Z) : HasDerivAt (fun r => f r j) (v j) t :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Z => ℝ) j).hasFDerivAt.comp_hasDerivAt t h
  have hh := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => (coord j).pow 2)
  apply hh.congr_deriv
  norm_num [dotProduct,mul_assoc,←Finset.mul_sum]

end
end SlabHeat3D
