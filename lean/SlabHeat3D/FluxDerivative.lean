import SlabHeat3D.CompactFlux
import SlabHeat3D.RegularizedRatio
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

def carrier (t y : ℝ) := Complex.exp (((-t*y:ℝ):ℂ)*I)
def multiplier (s t y q : ℝ) := carrier t y*(I*(s:ℂ)/t)*(q:ℂ)

theorem carrier_unit (t y : ℝ) : ‖carrier t y‖=1 := Complex.norm_exp_ofReal_mul_I _

theorem multiplier_main {s t y q v : ℝ} (ht : 0<t) (u a l : ℂ) :
    l*multiplier s t y q +
      a*((carrier t y*(((-t*v:ℝ):ℂ)*I)*(I*(s:ℂ)/t))*(q:ℂ)+
        carrier t y*(I*(s:ℂ)/t)*u) -
        a*carrier t y*((s*v*q:ℝ):ℂ) =
      carrier t y*(I*(s:ℂ)/t)*(l*q+a*u) := by
  have e : (t:ℂ)≠0 := by exact_mod_cast ht.ne'
  unfold multiplier
  push_cast
  field_simp
  linear_combination -a*carrier t y*s*v*q*t*(Complex.I_sq)

theorem multiplier_along {s t r D A : ℝ} (hs : 0<s) (ht : 0<t) (hr : 0<r)
    (hd : 0<D) (ha : 0≤A) {a : ℝ → ℂ} {f q : ℝ → ℝ} {l : ℂ} {v w : ℝ}
    (da : HasDerivAt a l 0) (df : HasDerivAt f v 0) (dq : HasDerivAt q w 0)
    (ba : ‖a 0‖≤A) (bl : ‖l‖≤A/r) (bq : |q 0|≤r^2/D) (bw : |w|≤15*r/D) :
    ∃ j, HasDerivAt (fun x => a x*multiplier s t (f x) (q x)) j 0 ∧
      ‖j-a 0*carrier t (f 0)*((s*v*q 0:ℝ):ℂ)‖≤16*s*A/t*r/D := by
  have e := (((df.const_mul (-t)).ofReal_comp.mul_const I).cexp.mul_const
    (I*(s:ℂ)/t)).mul dq.ofReal_comp
  refine ⟨_,da.mul e,?_⟩
  erw [multiplier_main (s := s) (y := f 0) (v := v) (q := q 0) ht (w:ℂ) (a 0) l]
  rw [norm_mul,norm_mul,carrier_unit,one_mul,norm_div,norm_mul,
    norm_I,one_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos hs,abs_of_pos ht]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (div_nonneg hs.le ht.le)).trans
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have h := add_le_add (mul_le_mul bl bq (abs_nonneg _) (by positivity))
    (mul_le_mul ba bw (abs_nonneg _) ha)
  apply (mul_le_mul_of_nonneg_left h (div_nonneg hs.le ht.le)).trans
  exact le_of_eq (by field_simp; ring)

/-- The positive regularization leaves a scalar part of the original
amplitude after the two gradient components are combined. -/
theorem combine_flux {a r t s A u v : ℝ} (ha : 0<a) (har : a≤r) (ht : 0<t)
    (scale : t*a^3=1) (hA : 0≤A) (z j k : ℂ) (hz : ‖z‖≤A)
    (hj : ‖j-z*((u*(u/(a^4+u^2+v^2)):ℝ):ℂ)‖≤
      16*s*A/t*r/min (a^4+u^2+v^2) (r^4))
    (hk : ‖k-z*((v*(v/(a^4+u^2+v^2)):ℝ):ℂ)‖≤
      16*s*A/t*r/min (a^4+u^2+v^2) (r^4)) :
    ‖z-j-k‖≤((1+32*s)*A/t)*r/min (a^4+u^2+v^2) (r^4) := by
  let D := a^4+u^2+v^2
  let B := min D (r^4)
  have hr := ha.trans_le har
  have hp : 0<D := by unfold D; positivity
  have bp : 0<B := lt_min hp (by positivity)
  have rem : ‖z*((a^4/D:ℝ):ℂ)‖≤A/t*r/B := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0<a^4/D)]
    have ar : a^4≤r/t := by
      rw [le_div_iff₀ ht]
      nlinarith only [har,congrArg (fun x : ℝ => x*a) scale]
    have l := div_le_div₀ (by positivity : 0≤r/t) ar bp (min_le_left D (r^4))
    exact (mul_le_mul hz l (by positivity) hA).trans (le_of_eq (by ring))
  have e : a^4/D+u*(u/D)+v*(v/D)=1 := by
    field_simp
    unfold D
    ring
  have eq : z-j-k=z*((a^4/D:ℝ):ℂ)-(j-z*((u*(u/D):ℝ):ℂ))-(k-z*((v*(v/D):ℝ):ℂ)) := by
    have h := congrArg (fun x : ℝ => (x:ℂ)) e
    push_cast at h
    push_cast
    linear_combination -z*h
  rw [eq]
  apply (norm_sub_le _ _).trans
  apply (add_le_add (norm_sub_le _ _) (le_refl _)).trans
  apply (add_le_add (add_le_add rem hj) hk).trans
  change A/t*r/B+16*s*A/t*r/B+16*s*A/t*r/B≤(1+32*s)*A/t*r/B
  exact le_of_eq (by ring)

end Dispersion

end
end SlabHeat3D
