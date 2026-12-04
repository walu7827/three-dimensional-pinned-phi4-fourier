import SlabHeat3D.OuterSummation
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

/-- Clipping at r^4 handles gradients larger than the natural variation
on the annulus. It is used only in estimates, never differentiated. -/
theorem ratio_size {r D u : ℝ} (hr : 0<r) (hd : 0<D) (hu : u^2≤D) :
    |u/D|≤r^2/min D (r^4) := by
  rw [abs_div,abs_of_pos hd]
  rcases le_total D (r^4) with h|h
  · rw [min_eq_left h]
    apply div_le_div_of_nonneg_right _ hd.le
    apply le_of_sq_le_sq _ (sq_nonneg _)
    rw [sq_abs]
    linarith only [hu,h]
  · rw [min_eq_right h,div_le_div_iff₀ hd (by positivity)]
    have e : |u| * r^2≤D := by
      nlinarith only [h,hu,sq_abs u,sq_nonneg (|u|-r^2)]
    nlinarith only [mul_le_mul_of_nonneg_right e (sq_nonneg r)]

theorem ratio_derivative_bound {r D u v w a b c : ℝ} (hr : 0<r) (hd : 0<D)
    (hu : u^2≤D) (hv : v^2≤D) (hw : w^2≤D)
    (ha : |a|≤3*r) (hb : |b|≤3*r) (hc : |c|≤3*r) :
    |(a*D-u*(2*v*b+2*w*c))/D^2|≤15*r/min D (r^4) := by
  have cross (x : ℝ) (hx : x^2≤D) : |u| * |x|≤D := by
    nlinarith only [hu,hx,sq_abs u,sq_abs x,sq_nonneg (|u|-|x|)]
  have p := mul_le_mul (cross v hv) hb (abs_nonneg b) hd.le
  have q := mul_le_mul (cross w hw) hc (abs_nonneg c) hd.le
  have aD := mul_le_mul_of_nonneg_right ha hd.le
  have e : |a*D-u*(2*v*b+2*w*c)|≤15*r*D := by
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_pos hd,abs_mul]
    apply (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg u))).trans
    simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [p,q,aD]
  rw [abs_div,abs_of_pos (sq_pos_of_pos hd)]
  apply le_trans (div_le_div_of_nonneg_right e (sq_nonneg D))
  rw [show 15*r*D/D^2=15*r/D by field_simp]
  exact div_le_div_of_nonneg_left (by positivity) (lt_min hd (by positivity)) (min_le_left _ _)

theorem ratio_along {U V W : ℝ → ℝ} {u v w r a : ℝ}
    (hr : 0<r) (ha : 0<a) (du : HasDerivAt U u 0)
    (dv : HasDerivAt V v 0) (dw : HasDerivAt W w 0)
    (bu : |u|≤3*r) (bv : |v|≤3*r) (bw : |w|≤3*r)
    (hu : U 0=V 0 ∨ U 0=W 0) :
    let D := fun t => a^4+V t^2+W t^2
    let q := fun t => U t/D t
    |q 0|≤r^2/min (D 0) (r^4) ∧
      ∃ l, HasDerivAt q l 0 ∧ |l|≤15*r/min (D 0) (r^4) := by
  intro D q
  have hd : 0<D 0 := by unfold D; positivity
  have ev : V 0^2≤D 0 := by unfold D; linarith only [sq_nonneg (W 0),show 0≤a^4 by positivity]
  have ew : W 0^2≤D 0 := by unfold D; linarith only [sq_nonneg (V 0),show 0≤a^4 by positivity]
  have eu : U 0^2≤D 0 := hu.elim (fun h => h.symm ▸ ev) (fun h => h.symm ▸ ew)
  have d : HasDerivAt D (2*V 0*v+2*W 0*w) 0 := by
    apply (((dv.pow 2).const_add (a^4)).add (dw.pow 2)).congr_deriv
    norm_num
  exact ⟨ratio_size hr hd eu,_,du.div d hd.ne',ratio_derivative_bound hr hd eu ev ew bu bv bw⟩

end Dispersion

end
end SlabHeat3D
