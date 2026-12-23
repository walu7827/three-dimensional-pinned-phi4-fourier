import SlabHeat3D.M4NewestGen

/-!
# M4: the rise work in the factorial inner product (le:gr-sum)

`rise_work_fact`: `(d+3)!⟨y,c𝖱x⟩=-c(d+1)!⟨𝖣^↓y,x⟩`, i.e. in the factorial inner product
the rise work of le:gr-sum is minus the descent paired with the lower level
(`𝖣^↓=-𝖱^*` there). `cSum_integral`: `(∫_0^T6(K U^*)_{[j]})=(6∫_0^TK U^*)_{[j]}`, the form of
`gr_loc_third`.
-/

namespace SlabHeat3D
open Finset Tensor FiniteMin Matrix EulerSum MeasureTheory Set
open scoped InnerProductSpace Matrix.Norms.L2Operator

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem rise_work_fact (A : Matrix I I ℝ) (d : ℕ) (x : Ten (SlabCoord I) (d+1)) (y : Ten (SlabCoord I) (d+3)) (c : ℝ) :
    ((d+3).factorial:ℝ)*⟪y,c • riseL A d x⟫_ℝ=-(c*(d+1).factorial)*⟪descL A d y,x⟫_ℝ := by
  simp only [descL,ContinuousLinearMap.smul_apply,inner_smul_left,inner_smul_right,
    ContinuousLinearMap.adjoint_inner_left,RCLike.conj_to_real]
  have h : ((d+1).factorial:ℝ) ≠ 0 := by positivity
  field_simp

section
variable {J' : Type*} [Fintype J'] [DecidableEq J'] {j : ℕ}

theorem cSum_integral {X : ℝ → Matrix J' J' ℝ} (hX : Continuous X) (T : ℝ) (hT : 0 ≤ T) (W : Ten J' j) :
    (∫ t in (0)..T,(6:ℝ) • (cSum (j:=j) (X t) : Ten J' j →L[ℝ] Ten J' j)) W=
      cSum (j:=j) ((6:ℝ) • ∫ t in Icc (0:ℝ) T,X t) W := by
  have hc : Continuous fun t => (6:ℝ) • (cSum (j:=j) (X t) : Ten J' j →L[ℝ] Ten J' j) :=
    continuous_const.smul (cSum_cont hX)
  rw [ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable _ _)]
  have e : (cSum (j:=j) ((6:ℝ) • (∫ t in Icc (0:ℝ) T,X t)) : Ten J' j →L[ℝ] Ten J' j)=
      cSumLin (J:=J') (j:=j) ((6:ℝ) • (∫ t in Icc (0:ℝ) T,X t)) := rfl
  rw [e,map_smul,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hT]
  have e2 : cSumLin (J:=J') (j:=j) (∫ t in (0)..T,X t)=∫ t in (0)..T,cSumLin (J:=J') (j:=j) (X t) :=
    ((cSumLin (J:=J') (j:=j)).toContinuousLinearMap.intervalIntegral_comp_comm (hX.intervalIntegrable _ _)).symm
  have c2 : Continuous fun t => cSumLin (J:=J') (j:=j) (X t) :=
    (LinearMap.continuous_of_finiteDimensional _).comp hX
  rw [e2,ContinuousLinearMap.smul_apply,ContinuousLinearMap.intervalIntegral_apply (c2.intervalIntegrable _ _),
    ← intervalIntegral.integral_smul]
  rfl
end

end SlabHeat3D
