import SlabHeat3D.ShearCubic
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Filter

structure GoodNormal (F : Direction → ℝ) (s : ℝ) (y e n : Direction) : Prop where
  axes : axesPair e n
  lower : 1/8≤|s*hess F y n n|
  upper : |s*hess F y n n|≤3
  mixed : |s*hess F y e n|≤3

theorem box_normal {f : PlanePoint → ℝ} {s : ℝ} {c : Control → Direction} {u : Control}
    (h : OnFixedBox f s c u (1/8)) {y : Direction} (hy : ‖y‖≤2) :
    ∃ e n, GoodNormal (zoomPhase f u (c u) (innerRadius f s c u)) s y e n := by
  let F := zoomPhase f u (c u) (innerRadius f s c u)
  have a := fixed_box_trace h y hy
  change 1/4≤|s*(hess F y ex ex+hess F y ey ey)| at a
  rw [mul_add] at a
  have q := abs_le.mp (le_of_eq h.1)
  obtain ⟨b,d,g,k⟩ := h.2 y hy
  rw [abs_le] at b d g k
  have x := abs_le.mp ((norm_fst_le y).trans hy)
  have z := abs_le.mp ((norm_snd_le y).trans hy)
  have l : |s*hess F y ex ex|≤3 := abs_le.mpr (by constructor <;> linarith only [q,x,b])
  have r : |s*hess F y ey ey|≤3 := abs_le.mpr (by constructor <;> linarith only [q,x,d])
  rcases le_or_gt (1/8) |s*hess F y ex ex| with v|v
  · exact ⟨ey,ex,Or.inl ⟨rfl,rfl⟩,v,l,abs_le.mpr (by constructor <;> linarith only [z,k])⟩
  · have w := a.trans (abs_add_le _ _)
    exact ⟨ex,ey,Or.inr ⟨rfl,rfl⟩,by linarith only [v,w],r,
      abs_le.mpr (by constructor <;> linarith only [z,g])⟩

theorem normal_nonzero {F : Direction → ℝ} {s : ℝ} {y e n : Direction}
    (h : GoodNormal F s y e n) : hess F y n n≠0 := by
  intro k
  have a := h.lower
  rw [k,mul_zero,abs_zero] at a
  norm_num at a

theorem normal_slope {F : Direction → ℝ} {s : ℝ} {y e n : Direction}
    (h : GoodNormal F s y e n) (hs : 0<s) :
    |-(hess F y e n)/hess F y n n|≤24 := by
  rw [abs_div,abs_neg,div_le_iff₀ (abs_pos.mpr (normal_nonzero h))]
  have a := h.lower
  have b := h.mixed
  rw [abs_mul,abs_of_pos hs] at a b
  apply le_of_mul_le_mul_left _ hs
  linarith only [a,b]

theorem shear_size {e n : Direction} (h : axesPair e n) {p : ℝ} (hp : |p|≤24) :
    ‖n‖≤25 ∧ ‖e+p • n‖≤25 := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp [ex,ey,Prod.norm_def] <;> linarith

end Dispersion

end
end SlabHeat3D
