import SlabHeat3D.SquareDecay
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Set

theorem profile_bounds {p : Direction → ℂ} (h : ContDiff ℝ 1 p) :
    ∃ B : ℝ, 0<B ∧ ∀ x : Direction, ‖x‖≤2 → ‖p x‖≤B ∧ ‖fderiv ℝ p x‖≤B := by
  obtain ⟨M,a⟩ := (isCompact_closedBall (0:Direction) 2).exists_bound_of_continuousOn
    h.continuous.continuousOn
  obtain ⟨N,b⟩ := (isCompact_closedBall (0:Direction) 2).exists_bound_of_continuousOn
    (h.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨1+|M|+|N|,by positivity,?_⟩
  intro x hx
  have k : x ∈ Metric.closedBall (0:Direction) 2 := by simpa [Metric.mem_closedBall] using hx
  constructor <;> linarith only [a x k,b x k,le_abs_self M,le_abs_self N,abs_nonneg M,abs_nonneg N]

def profileWeight (o : Direction) (R : ℝ) (a p : Direction → ℂ) (y : Direction) :=
  a (magnify o R y)*p y

theorem profile_weight {p : Direction → ℂ} (hp : ContDiff ℝ 1 p) :
    ∃ K : ℝ, 0<K ∧ ∀ {b δ u A a}, PatchAmplitude b δ u A a → 0≤A →
      ∀ (o : Direction) (R : ℝ), 0<R → R≤1 → PlaneWeight (profileWeight o R a p) (K*A) (K*A) := by
  obtain ⟨M,hM,bound⟩ := profile_bounds hp
  refine ⟨2*M,by positivity,?_⟩
  intro b δ u A a h ha o R hr le
  have size (x) : ‖a x‖≤A := by
    by_cases k : x ∈ tsupport a
    · exact h.size x k
    · simpa [image_eq_zero_of_notMem_tsupport k] using ha
  have slope (x n) (hn : coordinate n) : ‖fderiv ℝ a x n‖≤A := by
    by_cases k : x ∈ tsupport a
    · exact h.slope x k n hn
    · simpa [fderiv_of_notMem_tsupport ℝ k] using ha
  refine ⟨(h.smooth.comp (show ContDiff ℝ 1 (magnify o R) by unfold magnify; fun_prop)).mul hp,?_,?_⟩
  · intro y hy
    rw [profileWeight,norm_mul]
    apply (mul_le_mul (size _) (bound y hy).1 (norm_nonneg _) ha).trans
    linarith only [mul_nonneg hM.le ha]
  intro y hy n hn
  have d := ((h.smooth.differentiable one_ne_zero _).hasFDerivAt.comp y
    (((hasFDerivAt_id y).const_smul R).const_add o)).mul
    ((hp.differentiable one_ne_zero y).hasFDerivAt)
  unfold profileWeight
  erw [d.fderiv]
  rw [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
    smul_eq_mul,smul_eq_mul]
  apply (norm_add_le _ _).trans
  change ‖a (magnify o R y)*fderiv ℝ p y n‖+‖p y*fderiv ℝ a (magnify o R y) (R • n)‖≤_
  rw [map_smul,norm_mul,norm_mul,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
  have v : ‖n‖=1 := by rcases hn with rfl|rfl <;> simp [ex,ey,Prod.norm_def]
  have k := (fderiv ℝ p y).le_opNorm n
  rw [v,mul_one] at k
  have i := mul_le_mul (size (magnify o R y)) (k.trans (bound y hy).2) (norm_nonneg _) ha
  have j := mul_le_mul (bound y hy).1
    ((mul_le_of_le_one_left (norm_nonneg _) le).trans (slope (magnify o R y) n hn))
    (by positivity) hM.le
  linarith only [i,j]

end Dispersion

end
end SlabHeat3D
