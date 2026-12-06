import SlabHeat3D.FiniteProfile
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Set

def pullProfile (p : Direction → ℂ) (o : Direction) (R : ℝ) (x : Direction) :=
  p (R⁻¹ • (x-o))

variable {p : Direction → ℂ}

theorem pull_smooth (h : InnerProfile p) (o : Direction) (R : ℝ) :
    ContDiff ℝ 1 (pullProfile p o R) :=
  h.smooth.comp ((contDiff_id.sub contDiff_const).const_smul R⁻¹)

theorem pull_far (one : ∀ x, ‖x‖≤1 → p x=1) (o : Direction) {R : ℝ} (hr : 0<R) :
    tsupport (fun x => 1-pullProfile p o R x) ⊆ {x | R≤‖x-o‖} := by
  apply closure_minimal _ (isClosed_le continuous_const (by fun_prop))
  intro x hx
  change R≤‖x-o‖
  apply le_of_not_ge
  intro k
  apply hx
  exact sub_eq_zero.mpr (one _ (by
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hr,inv_mul_le_iff₀ hr,mul_one]
    exact k)).symm

theorem pull_slope (h : InnerProfile p) :
    ∃ B : ℝ, 0<B ∧ ∀ (o : Direction) (R : ℝ), 0<R → ∀ x d : Direction, coordinate d →
      ‖x-o‖*‖fderiv ℝ (pullProfile p o R) x d‖≤B := by
  obtain ⟨M,hm,bound⟩ := profile_bounds h.smooth
  have sub : tsupport p ⊆ {x | ‖x‖≤2} := by
    apply closure_minimal _ (isClosed_le continuous_norm continuous_const)
    exact fun x hx => le_of_not_gt (fun k => hx (h.outside x k))
  refine ⟨2*M,by positivity,?_⟩
  intro o R hr x d hd
  let y := R⁻¹ • (x-o)
  have j := (h.smooth.differentiable one_ne_zero y).hasFDerivAt.comp x
    (((hasFDerivAt_id x).sub_const o).const_smul R⁻¹)
  change ‖x-o‖*‖fderiv ℝ (p ∘ fun v => R⁻¹ • (v-o)) x d‖≤_
  erw [j.fderiv]
  change ‖x-o‖*‖fderiv ℝ p y (R⁻¹ • d)‖≤_
  by_cases k : y ∈ tsupport p
  · have small : ‖y‖≤2 := sub k
    have b := (bound y small).2
    have e : ‖d‖=1 := by rcases hd with rfl|rfl <;> simp [ex,ey,Prod.norm_def]
    apply (mul_le_mul_of_nonneg_left ((fderiv ℝ p y).le_opNorm _) (norm_nonneg _)).trans
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hr,e,mul_one]
    unfold y at small
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hr] at small
    exact (le_of_eq (by ring : ‖x-o‖*(‖fderiv ℝ p y‖*R⁻¹)=
      R⁻¹*‖x-o‖*‖fderiv ℝ p y‖)).trans (mul_le_mul small b (norm_nonneg _) (by norm_num))
  · rw [fderiv_of_notMem_tsupport ℝ k]
    simp only [ContinuousLinearMap.zero_apply,norm_zero,mul_zero]
    positivity

end Dispersion

end
end SlabHeat3D
