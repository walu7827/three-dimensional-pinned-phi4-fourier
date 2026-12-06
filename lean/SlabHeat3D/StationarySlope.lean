import SlabHeat3D.QuadraticTail
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Set

private theorem segment_slope {g : ℝ → ℝ} {x r : ℝ} (hx : |x|≤r)
    (h : ∀ y ∈ Icc (-r) r, ContDiffAt ℝ ⊤ g y) :
    ∃ y ∈ Icc (-r) r, |y|≤|x| ∧ g x-g 0=deriv g y*x := by
  have hr := (abs_nonneg _).trans hx
  have q {a b : ℝ} (p : a<b) (sub : Icc a b ⊆ Icc (-r) r) :
      ∃ y ∈ Icc a b, g b-g a=deriv g y*(b-a) := by
    obtain ⟨y,hy,e⟩ := exists_deriv_eq_slope g p
      (fun u hu => (h _ (sub hu)).continuousAt.continuousWithinAt)
      (fun u hu => ((h _ (sub (Ioo_subset_Icc_self hu))).differentiableAt
        (by simp)).differentiableWithinAt)
    exact ⟨y,Ioo_subset_Icc_self hy,((eq_div_iff (sub_pos.mpr p).ne').mp e).symm⟩
  rcases lt_trichotomy 0 x with k|k|k
  · have sub := Icc_subset_Icc (neg_nonpos.mpr hr) (abs_le.mp hx).2
    obtain ⟨y,hy,e⟩ := q k sub
    exact ⟨y,sub hy,by rw [abs_of_nonneg hy.1,abs_of_pos k]; exact hy.2,by simpa using e⟩
  · subst x
    exact ⟨0,⟨neg_nonpos.mpr hr,hr⟩,le_rfl,by simp⟩
  · have sub := Icc_subset_Icc (abs_le.mp hx).1 hr
    obtain ⟨y,hy,e⟩ := q k sub
    exact ⟨y,sub hy,by rw [abs_of_nonpos hy.2,abs_of_neg k]; exact neg_le_neg hy.1,by linarith⟩

/-- Bounds used on the actual normal ray, centered at a stationary point. -/
structure StationaryLine (f : ℝ → ℝ) (r M D : ℝ) : Prop where
  smooth : ∀ x ∈ Icc (-r) r, ContDiffAt ℝ ⊤ f x
  critical : deriv f 0=0
  second : ∀ x ∈ Icc (-r) r, 1≤M*|deriv (deriv f) x|
  third : ∀ x ∈ Icc (-r) r, |deriv (deriv (deriv f)) x|≤D

theorem stationary_slope {f : ℝ → ℝ} {r M D x : ℝ} (h : StationaryLine f r M D)
    (hx : |x|≤r) :
    |x|≤M*|deriv f x| ∧ |deriv f x-deriv (deriv f) 0*x|≤D*x^2 := by
  have sm (y) (hy : y ∈ Icc (-r) r) : ContDiffAt ℝ ⊤ (deriv f) y :=
    (h.smooth y hy).derivWithin le_top
  obtain ⟨y,_hy,hy,e⟩ := segment_slope hx sm
  rw [h.critical,sub_zero] at e
  have yr := hy.trans hx
  constructor
  · rw [e,abs_mul]
    linarith only [mul_le_mul_of_nonneg_right (h.second y (abs_le.mp yr)) (abs_nonneg x)]
  obtain ⟨z,hz,_,g⟩ := segment_slope yr (fun v hv => (sm v hv).derivWithin (m := ⊤) le_top)
  rw [e,←sub_mul,g,abs_mul,abs_mul,←sq_abs x,pow_two,←mul_assoc]
  have d := h.third z hz
  exact mul_le_mul_of_nonneg_right (mul_le_mul d hy (abs_nonneg _) ((abs_nonneg _).trans d))
    (abs_nonneg _)

end Dispersion

end
end SlabHeat3D
