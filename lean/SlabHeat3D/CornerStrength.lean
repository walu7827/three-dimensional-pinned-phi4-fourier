import SlabHeat3D.StableCubic
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Filter Set

theorem cubic_pair (x y : ℝ) :
    harmonicCubic x y ^ 2+harmonicCubic (-y) x ^ 2=(x^2+y^2)^3 := by
  unfold harmonicCubic
  ring

/-- At a zero direction, the infinitesimal rotation gives a nonzero
derivative. This checks simplicity without choosing any root labels. -/
theorem simple_cubic_direction {x y : ℝ} (hu : x^2+y^2=1) (h : harmonicCubic x y=0) :
    HasDerivAt (fun s => harmonicCubic (x-s*y) (y+s*x)) (-(3*harmonicCubic (-y) x)) 0 ∧
      |3*harmonicCubic (-y) x|=3 := by
  constructor
  · have dx := ((hasDerivAt_id' (0:ℝ)).mul_const y).const_sub x
    have dy := ((hasDerivAt_id' (0:ℝ)).mul_const x).const_add y
    apply ((dx.pow 3).sub ((dx.const_mul 3).mul (dy.pow 2))).congr_deriv
    simp only [harmonicCubic,Pi.pow_apply]
    ring
  · have e := cubic_pair x y
    rw [hu,h] at e
    have f : |harmonicCubic (-y) x|=1 := by
      rw [←Real.sqrt_sq_eq_abs,show harmonicCubic (-y) x ^ 2=1 by linarith only [e],Real.sqrt_one]
    rw [abs_mul,f,mul_one,abs_of_pos (by norm_num : (0:ℝ)<3)]

private theorem unit_box {x y : ℝ} (h : x^2+y^2=1) : x ∈ Icc (-1:ℝ) 1 := by
  constructor <;> nlinarith only [h,sq_nonneg y,sq_nonneg (x-1),sq_nonneg (x+1)]

/-- A single joint neighborhood works for every unit direction. No nearby
point is assumed stationary and no Hessian rank is assumed there. -/
theorem uniform_corner_strength {m : ℝ} (hm : 0<m) {v z : RealTriple}
    (hs : Stationary m v z) (hr : SmallRank m z) :
    ∀ᶠ q in 𝓝 ((m,v,z.2) : Moving), ∀ x y : ℝ, x^2+y^2=1 →
      4/Real.sqrt (m+6) < |third z q (x,y)|+|third z q (-y,x)| := by
  have hp : 0<Real.sqrt (m+6) := by positivity
  filter_upwards [uniform_corner_cubic hm hs hr (one_div_pos.mpr hp)] with q h x y hu
  have hx := unit_box hu
  have hy := unit_box (x := y) (y := x) (by linarith only [hu])
  have hn : -y ∈ Icc (-1:ℝ) 1 := ⟨by linarith only [hy.2],by linarith only [hy.1]⟩
  have bound (a b : ℝ) (e : |a-6*b/Real.sqrt (m+6)|<1/Real.sqrt (m+6)) :
      6*|b|/Real.sqrt (m+6) < |a|+1/Real.sqrt (m+6) := by
    have t := abs_sub_le (6*b/Real.sqrt (m+6)) a 0
    rw [sub_zero,sub_zero,abs_sub_comm,abs_div,abs_mul,abs_of_pos hp,
      abs_of_pos (by norm_num : (0:ℝ)<6)] at t
    linarith only [t,e]
  have e := bound _ _ (h x hx y hy)
  have f := bound _ _ (h (-y) hn x hx)
  have g := cubic_pair x y
  rw [hu,one_pow] at g
  have l : 1≤|harmonicCubic x y|+|harmonicCubic (-y) x| := by
    nlinarith only [g,sq_abs (harmonicCubic x y),sq_abs (harmonicCubic (-y) x),
      abs_nonneg (harmonicCubic x y),abs_nonneg (harmonicCubic (-y) x),
      mul_nonneg (abs_nonneg (harmonicCubic x y)) (abs_nonneg (harmonicCubic (-y) x))]
  have r := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left l
    (by norm_num : (0:ℝ)≤6)) hp.le
  simp only [div_eq_mul_inv] at e f r ⊢
  linarith only [e,f,r]

end Dispersion

end
end SlabHeat3D
