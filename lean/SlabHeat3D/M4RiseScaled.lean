import SlabHeat3D.M4RiseWork

/-!
# M4: the rise work of the rescaled levels

growing.tex, proof of le:gr-sum: "At higher levels the rise and the descent are coefficient
adjoints, and Lemma le:gr-identities gives `nεRe⟨Z_{i,l},𝖱Z_{i-1,l}⟩=b_0Re⟨Z_{i-1,l},(T_ret)Z_{i-1,l}⟩`
up to negligible errors." With `w_1^2=(d+3)!`, `w_0^2=(d+1)!` (the factorial norms, `recZ_scale`)
the rise of the rescaled levels is `(w_1/w_0)c𝖱`; if `c𝖣^↓y=-b_0Gx+E` then
`⟨w_1y,(w_1/w_0)c𝖱(w_0x)⟩=b_0⟨x̂,Gx̂⟩-w_0⟨E,x̂⟩` with `x̂=w_0x` (`rise_scaled`).
-/

namespace SlabHeat3D
open Finset Tensor FiniteMin Matrix
open scoped InnerProductSpace

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **The rise work of the rescaled levels.** -/
theorem rise_scaled (A : Matrix I I ℝ) (d : ℕ) (x : Ten (SlabCoord I) (d+1)) (y : Ten (SlabCoord I) (d+3))
    (c b0 : ℝ) (G : Ten (SlabCoord I) (d+1) →L[ℝ] Ten (SlabCoord I) (d+1)) {w0 w1 : ℝ} (hw0 : 0<w0)
    (h0 : w0^2=((d+1).factorial:ℝ)) (h1 : w1^2=((d+3).factorial:ℝ)) :
    ⟪w1 • y,((w1/w0) • (c • riseL A d)) (w0 • x)⟫_ℝ=
      b0*⟪w0 • x,G (w0 • x)⟫_ℝ-w0*⟪c • descL A d y+b0 • G x,w0 • x⟫_ℝ := by
  have hr := rise_work_fact A d x y c
  have e1 : ⟪w1 • y,((w1/w0) • (c • riseL A d)) (w0 • x)⟫_ℝ=w1^2*⟪y,c • riseL A d x⟫_ℝ := by
    simp only [ContinuousLinearMap.smul_apply,map_smul,inner_smul_left,inner_smul_right,RCLike.conj_to_real]
    field_simp
  rw [e1,h1,hr]
  simp only [map_smul,inner_smul_left,inner_smul_right,inner_add_left,RCLike.conj_to_real]
  rw [← h0,real_inner_comm x (G x)]
  ring

/-- **The rise work bound**: if `‖c𝖣^↓y+b_0Gx‖≤e` then
`⟨w_1y,(w_1/w_0)c𝖱(w_0x)⟩≤b_0⟨x̂,Gx̂⟩+w_0e‖x̂‖`. -/
theorem rise_scaled_le (A : Matrix I I ℝ) (d : ℕ) (x : Ten (SlabCoord I) (d+1)) (y : Ten (SlabCoord I) (d+3))
    (c b0 : ℝ) (G : Ten (SlabCoord I) (d+1) →L[ℝ] Ten (SlabCoord I) (d+1)) {w0 w1 e : ℝ} (hw0 : 0<w0)
    (h0 : w0^2=((d+1).factorial:ℝ)) (h1 : w1^2=((d+3).factorial:ℝ))
    (hE : ‖c • descL A d y+b0 • G x‖ ≤ e) :
    ⟪w1 • y,((w1/w0) • (c • riseL A d)) (w0 • x)⟫_ℝ ≤
      b0*⟪w0 • x,G (w0 • x)⟫_ℝ+w0*(e*‖w0 • x‖) := by
  rw [rise_scaled A d x y c b0 G hw0 h0 h1]
  have := (neg_abs_le ⟪c • descL A d y+b0 • G x,w0 • x⟫_ℝ).trans' (le_refl _)
  have h2 := abs_real_inner_le_norm (c • descL A d y+b0 • G x) (w0 • x)
  have h3 : ‖c • descL A d y+b0 • G x‖*‖w0 • x‖ ≤ e*‖w0 • x‖ := mul_le_mul_of_nonneg_right hE (norm_nonneg _)
  have h4 := neg_abs_le ⟪c • descL A d y+b0 • G x,w0 • x⟫_ℝ
  nlinarith

end SlabHeat3D
