import SlabHeat3D.SlitTrace
namespace SlabHeat3D
open Complex Filter MeasureTheory Set
open scoped Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The straight line integrals of the regularized function are taken at
a common height. Their individual infinite limits need not exist. -/
theorem half_strip_integral {F : ℂ → ℂ} {B : ℝ → ℂ} {x : ℝ} (hx : x≠0)
    (d0 : DifferentiableAt ℂ F 0)
    (hol : ∀ z : ℂ,z.re∈uIcc 0 x → z.re≠0 → DifferentiableAt ℂ F z)
    (trace : ∀ y,Tendsto F (𝓝[openBank x] (verticalPoint 0 y)) (𝓝 (B y)))
    (high : ∀ δ : ℝ,0<δ → ∃ Y : ℝ,∀ y,Y≤|y| →
      B y=F (verticalPoint 0 y) ∧ ∀ u∈uIcc 0 x,‖dslope F 0 (verticalPoint u y)‖≤δ) :
    Continuous (bankSlope F B) ∧
    Tendsto (fun T : ℝ => (∫ y in -T..T,dslope F 0 (verticalPoint x y))-
      (∫ y in -T..T,bankSlope F B y)) atTop (𝓝 0) := by
  obtain ⟨H,hc,hd,eq,ax⟩ := half_strip_extension hx d0 hol trace
  have h0 : Continuous (bankSlope F B) := by
    rw [←funext ax]
    exact hc.comp_continuous (continuous_vertical_point 0) (fun _ => ⟨left_mem_uIcc,trivial⟩)
  refine ⟨h0,?_⟩
  let edge := fun y : ℝ => ∫ u in (0:ℝ)..x,H (verticalPoint u y)
  have small (δ : ℝ) (dp : 0<δ) : ∃ Y : ℝ,∀ y,Y≤|y| → ‖edge y‖<δ := by
    let r := δ/(1+|x|)
    have rp : 0<r := by dsimp only [r]; positivity
    obtain ⟨Y,hh⟩ := high r rp
    refine ⟨max 1 Y,?_⟩
    intro y hy
    obtain ⟨same,b⟩ := hh y ((le_max_right ..).trans hy)
    have yn : y≠0 := abs_pos.mp (zero_lt_one.trans_le ((le_max_left ..).trans hy))
    have h : ‖edge y‖≤r*|x-0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro u hu
      have hu' := uIoc_subset_uIcc hu
      by_cases e : u=0
      · subst u
        have nz : verticalPoint 0 y≠0 := fun h => yn (congrArg Complex.im h)
        rw [ax,bankSlope,if_neg yn,same,←regular_slope_eq F nz]
        exact b _ hu'
      rw [eq _ hu' e]; exact b _ hu'
    rw [sub_zero] at h
    exact h.trans_lt ((mul_lt_mul_of_pos_left (by linarith : |x|<1+|x|) rp).trans_eq
      (div_mul_cancel₀ δ (by positivity)))
  have top : Tendsto edge atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr; intro δ dp
    obtain ⟨Y,h⟩ := small δ dp
    filter_upwards [eventually_ge_atTop Y] with y hy
    rw [dist_zero_right]; exact h y (hy.trans (le_abs_self _))
  have bot : Tendsto (fun T => edge (-T)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr; intro δ dp
    obtain ⟨Y,h⟩ := small δ dp
    filter_upwards [eventually_ge_atTop Y] with y hy
    rw [dist_zero_right]; exact h (-y) (by rw [abs_neg]; exact hy.trans (le_abs_self _))
  have lim := (top.sub bot).const_mul (-I)
  rw [sub_zero,mul_zero] at lim
  apply lim.congr'; apply Eventually.of_forall; intro T
  have rect := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn H
    (verticalPoint 0 (-T)) (verticalPoint x T)
    (hc.mono (fun _ h => ⟨h.1,trivial⟩))
    (fun z hz => (hd z ⟨hz.1,trivial⟩).differentiableWithinAt)
  change (∫ u in (0:ℝ)..x,H ((u:ℂ)+(-T:ℝ)*I))-(∫ u in (0:ℝ)..x,H ((u:ℂ)+(T:ℂ)*I))+
    I • (∫ y in -T..T,H ((x:ℂ)+(y:ℂ)*I))-I • (∫ y in -T..T,H (((0:ℝ):ℂ)+(y:ℂ)*I))=0 at rect
  simp_rw [←vertical_point_parts,ax,show ∀ y,H (verticalPoint x y)=dslope F 0 (verticalPoint x y) from
    fun y => eq _ right_mem_uIcc hx,smul_eq_mul] at rect
  let V := ∫ y in -T..T,dslope F 0 (verticalPoint x y)
  let W := ∫ y in -T..T,bankSlope F B y
  change edge (-T)-edge T+I*V-I*W=0 at rect
  change -I*(edge T-edge (-T))=V-W
  rw [show edge T-edge (-T)=I*(V-W) by linear_combination -rect,←mul_assoc,neg_mul,←sq,Complex.I_sq]
  simp

end
end SlabHeat3D
