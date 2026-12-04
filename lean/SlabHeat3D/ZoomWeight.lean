import SlabHeat3D.StripDecay
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Set

def zoomWeight (o : Direction) (R : ℝ) (a : Direction → ℂ) (y : Direction) :=
  a (magnify o R y)*boxCut y

structure PlaneWeight (w : Direction → ℂ) (A B : ℝ) : Prop where
  smooth : ContDiff ℝ 1 w
  size : ∀ y : Direction, ‖y‖≤2 → ‖w y‖≤A
  slope : ∀ y : Direction, ‖y‖≤2 → ∀ n, coordinate n → ‖fderiv ℝ w y n‖≤B

theorem zoom_weight :
    ∃ K : ℝ, 0<K ∧ ∀ {b δ u A a}, PatchAmplitude b δ u A a → 0≤A →
      ∀ (o : Direction) (R : ℝ), 0<R → R≤1 → PlaneWeight (zoomWeight o R a) A (K*A) := by
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:Direction) 2).exists_bound_of_continuousOn
    ((box_smooth 1).continuous_fderiv one_ne_zero).continuousOn
  refine ⟨1+|M|,by positivity,?_⟩
  intro b δ u A a h ha o R hr le
  have size (x) : ‖a x‖≤A := by
    by_cases p : x ∈ tsupport a
    · exact h.size x p
    · simpa [image_eq_zero_of_notMem_tsupport p] using ha
  have slope (x n) (hn : coordinate n) : ‖fderiv ℝ a x n‖≤A := by
    by_cases p : x ∈ tsupport a
    · exact h.slope x p n hn
    · simpa [fderiv_of_notMem_tsupport ℝ p] using ha
  refine ⟨(h.smooth.comp (show ContDiff ℝ 1 (magnify o R) by unfold magnify; fun_prop)).mul
    (box_smooth 1),?_,?_⟩
  · intro y _
    rw [zoomWeight,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (box_bounds y).1).trans (size _)
  intro y hy n hn
  have p := ((h.smooth.differentiable one_ne_zero _).hasFDerivAt.comp y
    (((hasFDerivAt_id y).const_smul R).const_add o)).mul
    (((box_smooth 1).differentiable one_ne_zero y).hasFDerivAt)
  unfold zoomWeight
  erw [p.fderiv]
  rw [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
    smul_eq_mul,smul_eq_mul]
  apply (norm_add_le _ _).trans
  change ‖a (magnify o R y)*fderiv ℝ boxCut y n‖+
    ‖boxCut y*fderiv ℝ a (magnify o R y) (R • n)‖≤_
  rw [map_smul,norm_mul,norm_mul,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
  have k := (hM y (by simpa [Metric.mem_closedBall] using hy)).trans (le_abs_self M)
  have v : ‖n‖=1 := by rcases hn with rfl|rfl <;> simp [ex,ey,Prod.norm_def]
  have d := (fderiv ℝ boxCut y).le_opNorm n
  rw [v,mul_one] at d
  have i := mul_le_mul (size (magnify o R y)) (d.trans k) (norm_nonneg _) ha
  have j := (mul_le_of_le_one_left (mul_nonneg hr.le
    (norm_nonneg (fderiv ℝ a (magnify o R y) n))) (box_bounds y).1).trans
      ((mul_le_of_le_one_left (norm_nonneg _) le).trans (slope _ n hn))
  linarith only [i,j]

end Dispersion

end
end SlabHeat3D
