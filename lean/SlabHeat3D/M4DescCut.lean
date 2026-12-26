import SlabHeat3D.M4SumCoarse2

/-!
# M4: moving the descent cut from `U_*` to `T_*`

le:gr-identities completes the descent kernel to `U_*`, while the insertion multiplier (and so the
return term of `grade_full`) is cut at `T_*<U_*`. `desc_cut_change`: the descent error at the cut
`T` is the one at `T_d` plus the return tail, `|b_0|·6j(∫_T^{T_d}‖K‖)‖Z_i‖` (`cSum_ret_le`).
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor Set EulerSum
open scoped BigOperators Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]

/-- **The descent error with the cut moved from `T_d` to `T`.** -/
theorem desc_cut_change (hn : 0<n) {U : Matrix (Site n M) (Site n M) ℝ} (hu : Uᵀ=U) {T Td Kt : ℝ} (hT : 0 ≤ T)
    (hTd : T ≤ Td) (hKt : (∫ t in T..Td,‖kernel197 U t true‖) ≤ Kt) {j : ℕ}
    (A W : Ten (SlabCoord (Site n M)) j) (b0 : ℝ) {e : ℝ}
    (h : ‖A+b0 • (∫ t in (0)..Td,((6:ℝ) • (cSum (j:=j) (returnMatrix203 U t) :
      Ten (SlabCoord (Site n M)) j →L[ℝ] Ten (SlabCoord (Site n M)) j))) W‖ ≤ e) :
    ‖A+b0 • (∫ t in (0)..T,((6:ℝ) • (cSum (j:=j) (returnMatrix203 U t) :
      Ten (SlabCoord (Site n M)) j →L[ℝ] Ten (SlabCoord (Site n M)) j))) W‖ ≤ e+|b0| * (6*j*Kt*‖W‖) := by
  have hRc := return_cont203 U
  set F : ℝ → (Ten (SlabCoord (Site n M)) j →L[ℝ] Ten (SlabCoord (Site n M)) j) :=
    fun t => (6:ℝ) • (cSum (j:=j) (returnMatrix203 U t) : Ten (SlabCoord (Site n M)) j →L[ℝ] Ten (SlabCoord (Site n M)) j)
  have hFc : Continuous F := continuous_const.smul (cSum_cont hRc)
  have hsplit : (∫ t in (0)..Td,F t)=(∫ t in (0)..T,F t)+∫ t in T..Td,F t :=
    (intervalIntegral.integral_add_adjacent_intervals (hFc.intervalIntegrable _ _) (hFc.intervalIntegrable _ _)).symm
  have hKc : Continuous fun t => ‖kernel197 U t true‖ := continuous_norm.comp (continuous_matrix (kernel_cont203 U))
  have hFn : ‖∫ t in T..Td,F t‖ ≤ 6*j*Kt := by
    refine (intervalIntegral.norm_integral_le_integral_norm hTd).trans ?_
    have hmono : (∫ t in T..Td,‖F t‖) ≤ ∫ t in T..Td,6*j*‖kernel197 U t true‖ := by
      refine intervalIntegral.integral_mono_on hTd (hFc.norm.intervalIntegrable _ _)
        ((continuous_const.mul hKc).intervalIntegrable _ _) fun t ht => ?_
      simp only [F]
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 6)]
      have := cSum_ret_le hn hu (hT.trans ht.1) (j:=j)
      nlinarith
    refine hmono.trans ?_
    rw [intervalIntegral.integral_const_mul]
    have : (0:ℝ) ≤ 6*j := by positivity
    exact mul_le_mul_of_nonneg_left hKt this
  have hW : ‖(∫ t in T..Td,F t) W‖ ≤ 6*j*Kt*‖W‖ :=
    (ContinuousLinearMap.le_opNorm _ W).trans (mul_le_mul_of_nonneg_right hFn (norm_nonneg W))
  rw [hsplit,ContinuousLinearMap.add_apply,smul_add] at h
  have heq : A+b0 • (∫ t in (0)..T,F t) W=(A+(b0 • (∫ t in (0)..T,F t) W+b0 • (∫ t in T..Td,F t) W))-
      b0 • (∫ t in T..Td,F t) W := by abel
  rw [heq]
  refine (norm_sub_le _ _).trans (add_le_add h ?_)
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hW (abs_nonneg _)

/-- **The return integral on a segment as an operator.** -/
theorem ret_seg_le (hn : 0<n) {U : Matrix (Site n M) (Site n M) ℝ} (hu : Uᵀ=U) {T Td Kt : ℝ} (hT : 0 ≤ T)
    (hTd : T ≤ Td) (hKt : (∫ t in T..Td,‖kernel197 U t true‖) ≤ Kt) {j : ℕ} (W : Ten (SlabCoord (Site n M)) j) :
    ‖(∫ t in T..Td,((6:ℝ) • (cSum (j:=j) (returnMatrix203 U t) :
      Ten (SlabCoord (Site n M)) j →L[ℝ] Ten (SlabCoord (Site n M)) j))) W‖ ≤ 6*j*Kt*‖W‖ := by
  have hRc := return_cont203 U
  set F : ℝ → (Ten (SlabCoord (Site n M)) j →L[ℝ] Ten (SlabCoord (Site n M)) j) :=
    fun t => (6:ℝ) • (cSum (j:=j) (returnMatrix203 U t) : Ten (SlabCoord (Site n M)) j →L[ℝ] Ten (SlabCoord (Site n M)) j)
  have hFc : Continuous F := continuous_const.smul (cSum_cont hRc)
  have hKc : Continuous fun t => ‖kernel197 U t true‖ := continuous_norm.comp (continuous_matrix (kernel_cont203 U))
  have hFn : ‖∫ t in T..Td,F t‖ ≤ 6*j*Kt := by
    refine (intervalIntegral.norm_integral_le_integral_norm hTd).trans ?_
    have hmono : (∫ t in T..Td,‖F t‖) ≤ ∫ t in T..Td,6*j*‖kernel197 U t true‖ := by
      refine intervalIntegral.integral_mono_on hTd (hFc.norm.intervalIntegrable _ _)
        ((continuous_const.mul hKc).intervalIntegrable _ _) fun t ht => ?_
      simp only [F]
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 6)]
      have := cSum_ret_le hn hu (hT.trans ht.1) (j:=j)
      nlinarith
    refine hmono.trans ?_
    rw [intervalIntegral.integral_const_mul]
    have : (0:ℝ) ≤ 6*j := by positivity
    exact mul_le_mul_of_nonneg_left hKt this
  exact (ContinuousLinearMap.le_opNorm _ W).trans (mul_le_mul_of_nonneg_right hFn (norm_nonneg W))

end
end SlabHeat3D
