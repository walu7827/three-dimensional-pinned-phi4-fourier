import SlabHeat3D.BackwardNodes
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set
open scoped Matrix

theorem backward_node_mem {h : ℝ} (hh : 0<h) (i : Fin 13) :
    (i.val:ℝ)*h ∈ Icc (0:ℝ) (12*h) := by
  have p : i.val≤12 := by omega
  exact ⟨by positivity,mul_le_mul_of_nonneg_right (by exact_mod_cast p) hh.le⟩

/-- Taylor on the entire backward window, including the endpoint
at zero. The thirteenth derivative is bounded only on this window. -/
theorem backward_node_remainder {f : ℝ → ℝ} (hf : ContDiff ℝ 13 f) {h : ℝ} (hh : 0<h)
    {D : ℝ} (hd : 0≤D) (hD : ∀ s ∈ Icc (0:ℝ) (12*h),|iteratedDeriv 13 f s|≤D)
    (i : Fin 13) :
    |f (i.val*h)-(backwardNodes *ᵥ nodeTaylor f h) i|≤D*(12*h)^13 := by
  have p : 0<12*h := by positivity
  have w := backward_node_mem hh i
  have h' : ContDiff ℝ (↑(12:ℕ)+1) f := by norm_num; exact hf
  have g := taylor_mean_remainder_bound (n:=12) (C:=D) p.le h'.contDiffOn w
    (by
      intro y hy
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc p) (by
        norm_num; exact hf.contDiffAt) hy,Real.norm_eq_abs]
      exact hD y hy)
  rw [Real.norm_eq_abs,sub_zero] at g
  rw [node_taylor_value]
  apply g.trans
  apply (div_le_self (by positivity) (by norm_num [Nat.factorial])).trans
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ w.1 w.2 _) hd

theorem backward_interpolation {f : ℝ → ℝ} (hf : ContDiff ℝ 13 f) {h : ℝ} (hh : 0<h)
    {D F : ℝ} (hd : 0≤D) (hD : ∀ s ∈ Icc (0:ℝ) (12*h),|iteratedDeriv 13 f s|≤D)
    (values : ∀ i : Fin 13,|f (i.val*h)|≤F) :
    h*|deriv f 0|≤nodeCost*(F+D*(12*h)^13) := by
  rw [←abs_of_pos hh,←abs_mul,abs_of_pos hh,←node_linear_value hf hh]
  apply backward_linear_bound; intro i
  have r := backward_node_remainder hf hh hd hD i
  exact (abs_le.mpr ⟨by linarith [(abs_le.mp r).2,(abs_le.mp (values i)).1],
    by linarith [(abs_le.mp r).1,(abs_le.mp (values i)).2]⟩)

end
end SlabHeat3D
