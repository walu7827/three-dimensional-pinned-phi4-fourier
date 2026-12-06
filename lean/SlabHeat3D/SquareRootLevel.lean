import SlabHeat3D.AxisSquare
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Set

variable {L : ℝ} {f d : ℝ → ℝ}

theorem square_mvt (h : ∀ z, |z|≤L → HasDerivAt f (d z) z)
    {x y : ℝ} (hx : |x|≤L) (hy : |y|≤L) :
    ∃ z, |z|≤L ∧ f y-f x=d z*(y-x) := by
  have aux (a b : ℝ) (ha : |a|≤L) (hb : |b|≤L) (lt : a<b) :
      ∃ z, |z|≤L ∧ f b-f a=d z*(b-a) := by
    have sub (z) (hz : z ∈ Icc a b) : |z|≤L :=
      abs_le.mpr ⟨(abs_le.mp ha).1.trans hz.1,hz.2.trans (abs_le.mp hb).2⟩
    obtain ⟨z,hz,eq⟩ := exists_hasDerivAt_eq_slope f d lt
      (fun z hz => (h z (sub z hz)).continuousAt.continuousWithinAt)
      (fun z hz => h z (sub z (Ioo_subset_Icc_self hz)))
    exact ⟨z,sub z (Ioo_subset_Icc_self hz),((eq_div_iff (sub_ne_zero.mpr lt.ne')).mp eq).symm⟩
  rcases lt_trichotomy x y with k|rfl|k
  · exact aux x y hx hy k
  · exact ⟨x,hx,by simp⟩
  · obtain ⟨z,p,q⟩ := aux y x hy hx k
    exact ⟨z,p,by linarith only [q]⟩

theorem square_move (h : ∀ z, |z|≤L → HasDerivAt f (d z) z)
    (b : ∀ z, |z|≤L → |d z|≤3) {x : ℝ} (hx : |x|≤L) :
    |f x-f 0|≤3*|x| := by
  obtain ⟨z,hz,eq⟩ := square_mvt h (by simpa using (abs_nonneg x).trans hx : |(0:ℝ)|≤L) hx
  rw [eq,sub_zero,abs_mul]
  exact mul_le_mul_of_nonneg_right (b z hz) (abs_nonneg _)

theorem square_unique (h : ∀ z, |z|≤L → HasDerivAt f (d z) z)
    (b : ∀ z, |z|≤L → 1/8≤|d z|) {x y : ℝ} (hx : |x|≤L) (hy : |y|≤L)
    (eq : f x=f y) : x=y := by
  obtain ⟨z,hz,k⟩ := square_mvt h hx hy
  have nz := abs_pos.mp (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/8) (b z hz))
  rw [eq,sub_self] at k
  exact (sub_eq_zero.mp ((mul_eq_zero.mp k.symm).resolve_left nz)).symm

theorem square_zero (p : 0<L) (h : ∀ z, |z|≤L → HasDerivAt f (d z) z)
    (c : ∀ z, |z|≤L → ContinuousAt d z) (b : ∀ z, |z|≤L → 1/8≤|d z|)
    (a : |f 0|<L/32) : ∃ x, |x|≤L/4 ∧ f x=0 := by
  obtain ⟨m,hm,k⟩ := signed_multiplier (a := -L) (b := L) (by linarith) (by norm_num : (0:ℝ)<8)
    (fun z hz => (c z (abs_le.mpr hz)).continuousWithinAt)
    (fun z hz => by linarith only [b z (abs_le.mpr hz)])
  have h0 : |(0:ℝ)|≤L := by simpa using p.le
  obtain ⟨u,hu,eu⟩ := square_mvt h (x := -(L/4)) (by rw [abs_neg,abs_of_pos (by positivity)]; linarith) h0
  obtain ⟨v,hv,ev⟩ := square_mvt h h0 (y := L/4) (by rw [abs_of_pos (by positivity)]; linarith)
  have mid : |m*f 0|<L/4 := by rw [abs_mul,hm]; linarith
  have lo := mul_le_mul_of_nonneg_right (k u (abs_le.mp hu)) p.le
  have hi := mul_le_mul_of_nonneg_right (k v (abs_le.mp hv)) p.le
  have ends : (0:ℝ) ∈ Icc (m*f (-(L/4))) (m*f (L/4)) := by
    constructor <;> linarith only [lo,hi,abs_lt.mp mid,congrArg (m * ·) eu,congrArg (m * ·) ev]
  have cf : ContinuousOn (fun x => m*f x) (Icc (-(L/4)) (L/4)) := by
    intro x hx
    exact (continuousAt_const.mul (h x ((abs_le.mpr hx).trans (by linarith))).continuousAt).continuousWithinAt
  obtain ⟨x,hx,eq⟩ := intermediate_value_Icc (by linarith) cf ends
  exact ⟨x,abs_le.mpr hx,(mul_eq_zero.mp eq).resolve_left (abs_pos.mp (by linarith))⟩

end Dispersion

end
end SlabHeat3D
