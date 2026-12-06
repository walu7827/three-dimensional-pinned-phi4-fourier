import SlabHeat3D.RectangleParts
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Set

theorem rectangle_bound {a b c d t A B K L : ℝ} {f g : ℝ → ℝ} {w W : ℝ → ℝ → ℂ}
    (hab : a≤b) (hcd : c≤d) (hk : 0≤K) (hl : 0≤L)
    (hf : PrimitiveBound a b t K f) (hg : PrimitiveBound c d t L g)
    (h : RectangleAmplitude a b c d A B w W) :
    ‖rectangleOsc a b c d t f g w‖≤K*L*(A+(d-c)*B) := by
  have edge := (weight_primitive hab hf.1 h.top hf.2).trans
    (mul_le_mul_of_nonneg_left h.top_cost hk)
  have upper := hg.2 d (right_mem_Icc.mpr hcd)
  have mix (y : ℝ) (hy : y ∈ Icc c d) :
      ‖(∫ x in a..b, osc t f x*W x y)*(∫ z in c..y, osc t g z)‖≤K*B*L := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (hg.2 y hy) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_right ((weight_primitive hab hf.1 (h.horizontal y hy) hf.2).trans
        (mul_le_mul_of_nonneg_left (h.mixed_cost y hy) hk)) hl)
  have rem := intervalIntegral.norm_integral_le_of_norm_le_const (a := c) (b := d)
    (f := fun y => (∫ x in a..b, osc t f x*W x y)*(∫ z in c..y, osc t g z))
    (C := K*B*L) (by rw [uIoc_of_le hcd]; exact fun y hy => mix y (Ioc_subset_Icc_self hy))
  rw [abs_of_nonneg (sub_nonneg.mpr hcd)] at rem
  have q := rectangle_identity (t := t) hab hcd hf.1 hg.1 h
  dsimp only at q
  rw [q]
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  have r := (mul_le_mul_of_nonneg_left upper
    (norm_nonneg (∫ x in a..b, osc t f x*w x d))).trans (mul_le_mul_of_nonneg_right edge hl)
  linarith only [r,rem]

/-- Convenient sufficient bounds on a nonseparable amplitude. -/
theorem rectangle_amplitude_of_bounds {a b c d A B C D : ℝ} (hab : a≤b)
    {w W : ℝ → ℝ → ℂ}
    (v : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, HasDerivAt (w x) (W x y) y)
    (j : ContinuousOn (Function.uncurry W) (Icc a b ×ˢ Icc c d))
    (p : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 (fun z => w z d) x)
    (q : ∀ y ∈ Icc c d, ∀ x ∈ Icc a b, ContDiffAt ℝ 1 (fun z => W z y) x)
    (a₀ : ‖w b d‖≤A) (a₁ : ∀ x ∈ Icc a b, ‖deriv (fun z => w z d) x‖≤B)
    (a₂ : ∀ y ∈ Icc c d, ‖W b y‖≤C)
    (a₃ : ∀ y ∈ Icc c d, ∀ x ∈ Icc a b, ‖deriv (fun z => W z y) x‖≤D) :
    RectangleAmplitude a b c d (A+(b-a)*B) (C+(b-a)*D) w W :=
  ⟨v,j,p,q,line_budget_bound hab a₀ a₁,fun y hy => line_budget_bound hab (a₂ y hy) (a₃ y hy)⟩

end Dispersion

end
end SlabHeat3D
