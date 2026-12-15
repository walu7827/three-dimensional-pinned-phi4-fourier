import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # M3, the proof of (stable): the energy identity and the interior bound

Paper (technical.tex, proof of (stable)): from
`n(-K₀+B₀^*B₀)u+nε²M_G d=o(1)`, "The real part gives `√n‖B₀u‖=O(1)`, and
the equation implies `‖K₀u‖=o(1)`" … "`‖K₀^{-1}E‖≤C_{θ_*}N`,
`‖B₀K₀^{-1}E‖≤C_{θ_*}√N`. Apply these bounds to the equation for `u` to
obtain `‖Eu‖=o(1)`."

Quantitative form, with the equation divided by `n`:
`(-K+B^*B)u+w=z`, `K` skew. Then `‖Bu‖²=⟨u,z-w⟩` and
`‖Ku‖≤‖B‖‖Bu‖+‖w‖+‖z‖`. If `S=K^{-1}E` satisfies `S K=E`, `S E=S` and
`S^*=-S` (`E` an orthogonal projection commuting with the skew `K`), then
`‖Eu‖≤‖BS‖‖Bu‖+‖S‖(‖Ew‖+‖z‖)`.
-/

namespace SlabHeat3D
open scoped InnerProductSpace

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

/-- **The real part of the energy equation.** -/
theorem stable_energy {K : V →L[ℝ] V} (hK : ∀ v,⟪v,K v⟫_ℝ=0) (B : V →L[ℝ] W) {u w z : V}
    (eq : -K u+(ContinuousLinearMap.adjoint B) (B u)+w=z) :
    ‖B u‖^2=⟪u,z-w⟫_ℝ := by
  rw [← eq,add_sub_cancel_right,inner_add_right,inner_neg_right,hK,neg_zero,zero_add,
    ContinuousLinearMap.adjoint_inner_right,real_inner_self_eq_norm_sq]

/-- **The equation then controls `K u`.** -/
theorem stable_skew_bound {K : V →L[ℝ] V} (B : V →L[ℝ] W) {u w z : V}
    (eq : -K u+(ContinuousLinearMap.adjoint B) (B u)+w=z) :
    ‖K u‖ ≤ ‖B‖*‖B u‖+‖w‖+‖z‖ := by
  have : K u=(ContinuousLinearMap.adjoint B) (B u)+w-z := by rw [← eq]; abel
  rw [this]
  have a := (ContinuousLinearMap.adjoint B).le_opNorm (B u)
  rw [LinearIsometryEquiv.norm_map] at a
  calc ‖(ContinuousLinearMap.adjoint B) (B u)+w-z‖
      ≤ ‖(ContinuousLinearMap.adjoint B) (B u)‖+‖w‖+‖z‖ := norm_sub_le_of_le (norm_add_le _ _) le_rfl
    _ ≤ _ := by linarith

/-- **The interior bound**: `‖Eu‖≤‖BS‖‖Bu‖+‖S‖(‖Ew‖+‖z‖)`. -/
theorem stable_interior {K E S : V →L[ℝ] V} (B : V →L[ℝ] W) (hSK : S.comp K=E) (hSE : S.comp E=S)
    (hS : ContinuousLinearMap.adjoint S=-S) {u w z : V}
    (eq : -K u+(ContinuousLinearMap.adjoint B) (B u)+w=z) :
    ‖E u‖ ≤ ‖B.comp S‖*‖B u‖+‖S‖*(‖E w‖+‖z‖) := by
  have hKu : K u=(ContinuousLinearMap.adjoint B) (B u)+w-z := by rw [← eq]; abel
  have hEu : E u=S ((ContinuousLinearMap.adjoint B) (B u))+S (E w)-S z := by
    have e1 : E u=S (K u) := by rw [← hSK]; rfl
    have e2 : S (E w)=S w := by rw [← ContinuousLinearMap.comp_apply S E,hSE]
    rw [e1,e2,hKu,map_sub,map_add]
  -- `S B^* = -(B S)^*`
  have adj : S.comp (ContinuousLinearMap.adjoint B)=-(ContinuousLinearMap.adjoint (B.comp S)) := by
    rw [ContinuousLinearMap.adjoint_comp,hS]; ext v; simp
  have n1 : ‖S ((ContinuousLinearMap.adjoint B) (B u))‖ ≤ ‖B.comp S‖*‖B u‖ := by
    rw [← ContinuousLinearMap.comp_apply,adj]
    calc _ ≤ ‖-(ContinuousLinearMap.adjoint (B.comp S))‖*‖B u‖ := ContinuousLinearMap.le_opNorm _ _
      _ = _ := by rw [norm_neg,LinearIsometryEquiv.norm_map]
  rw [hEu]
  calc ‖S ((ContinuousLinearMap.adjoint B) (B u))+S (E w)-S z‖
      ≤ ‖S ((ContinuousLinearMap.adjoint B) (B u))‖+‖S (E w)‖+‖S z‖ :=
        norm_sub_le_of_le (norm_add_le _ _) le_rfl
    _ ≤ ‖B.comp S‖*‖B u‖+‖S‖*‖E w‖+‖S‖*‖z‖ := by
        gcongr
        · exact S.le_opNorm _
        · exact S.le_opNorm _
    _ = _ := by ring

end SlabHeat3D
