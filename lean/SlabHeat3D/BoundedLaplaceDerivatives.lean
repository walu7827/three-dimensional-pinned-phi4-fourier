import SlabHeat3D.LaplaceDampedTrace
namespace SlabHeat3D
open Complex MeasureTheory Set Filter
open scoped Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem bounded_laplace_norm {z : ℂ} (hz : 0<z.re) {f : ℝ → ℂ} {A : ℝ}
    (h : ∀ s,0≤s → ‖f s‖≤A) : ‖timeLaplace z f‖≤A/z.re := by
  have g := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz) 0).mul_const A
  have b : ‖timeLaplace z f‖≤∫ t in Ioi (0:ℝ),Real.exp (-z.re*t)*A := by
    apply norm_integral_le_of_norm_le g
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
    rw [norm_mul,laplace_weight_norm]
    exact mul_le_mul_of_nonneg_left (h t ht.le) (Real.exp_pos _).le
  refine b.trans_eq ?_
  rw [integral_mul_const,integral_exp_mul_Ioi (neg_lt_zero.mpr hz)]
  simp; ring

theorem laplace_constant {z : ℂ} (hz : 0<z.re) (c : ℂ) : timeLaplace z (fun _ => c)=c/z := by
  unfold timeLaplace laplaceWeight
  erw [integral_mul_const c (fun t : ℝ => Complex.exp (-z*(t:ℂ))),integral_exp_mul_complex_Ioi (a:=-z) (by simpa using hz)]
  simp; ring

theorem laplace_centered {z : ℂ} (hz : 0<z.re) {q : ℝ → ℂ} (hc : Continuous q)
    {A : ℝ} (bound : ∀ t,0≤t → ‖q t‖≤A) :
    timeLaplace z (fun t => q t-q 0)=timeLaplace z q-q 0/z := by
  have a := laplace_integrable_of_bounded hz hc bound
  have b := laplace_integrable_of_bounded (q:=fun _ => q 0) hz continuous_const (fun _ _ => le_refl _)
  rw [←laplace_constant hz (q 0)]
  unfold timeLaplace; simp only [mul_sub]; exact integral_sub a b

/-- Integration by parts on the positive half-line with the initial trace. -/
theorem laplace_derivative {z : ℂ} (hz : 0<z.re) {q p : ℝ → ℂ}
    (hd : ∀ t,HasDerivAt q (p t) t) (pc : Continuous p) {A B : ℝ}
    (qa : ∀ t,0≤t → ‖q t‖≤A) (pb : ∀ t,0≤t → ‖p t‖≤B) :
    z*timeLaplace z q=timeLaplace z p+q 0 := by
  let w := laplaceWeight z
  have qi := laplace_integrable_of_bounded hz (continuous_iff_continuousAt.mpr (fun t => (hd t).continuousAt)) qa
  have pi' := laplace_integrable_of_bounded hz pc pb
  have id (t : ℝ) : HasDerivAt (fun s => w s*q s) (w t*p t-z*(w t*q t)) t := by
    convert (laplace_weight_derivative z t).mul (hd t) using 1; dsimp only [w]; ring
  have e := integral_Ioi_of_hasDerivAt_of_tendsto' (a:=(0:ℝ)) (fun t _ => id t)
    (pi'.sub (qi.const_mul z)) (laplace_weighted_tendsto hz qa)
  change (∫ t in Ioi (0:ℝ),w t*p t-z*(w t*q t))=0-w 0*q 0 at e
  erw [integral_sub pi' (qi.const_mul z),integral_const_mul z (fun s => laplaceWeight z s*q s)] at e
  have w0 : w 0=1 := by simp [w,laplaceWeight]
  rw [w0,one_mul,zero_sub] at e
  change z*(∫ t in Ioi (0:ℝ),w t*q t)=(∫ t in Ioi (0:ℝ),w t*p t)+q 0
  linear_combination -e

theorem second_laplace_decay {z : ℂ} (hz : 0<z.re) {f p a : ℝ → ℂ}
    (f0 : f 0=0) (df : ∀ t,HasDerivAt f (p t) t) (dp : ∀ t,HasDerivAt p (a t) t)
    (ac : Continuous a) {A B C : ℝ} (fb : ∀ t,0≤t → ‖f t‖≤A) (pb : ∀ t,0≤t → ‖p t‖≤B)
    (ab : ∀ t,0≤t → ‖a t‖≤C) :
    ‖z‖^2*‖timeLaplace z f‖≤C/z.re+‖p 0‖ := by
  have first := laplace_derivative hz df (continuous_iff_continuousAt.mpr (fun t => (dp t).continuousAt)) fb pb
  rw [f0,add_zero] at first
  have second := laplace_derivative hz dp ac pb ab
  rw [←first,←mul_assoc,←sq] at second
  calc
    _ = ‖z^2*timeLaplace z f‖ := by rw [norm_mul,norm_pow]
    _ = _ := congrArg norm second
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add (bounded_laplace_norm hz ab) le_rfl)

end
end SlabHeat3D
