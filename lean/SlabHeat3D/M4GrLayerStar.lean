import SlabHeat3D.M4GrLayer

/-!
# M4: le:gr-layer, the bound on `‖C_j^*Z‖`

growing.tex, le:gr-layer, second bound, the `C_j^*` half: "with the friction
this gives the second bound". Since `C^T+C=-2Γ` (`drift_add_transpose`),
`C_j^*Z=-C_jZ-2∑_i(Γ)_iZ`, and the first bound with Cauchy–Schwarz over the
`j` legs gives `‖C_j^*Z‖≤‖C_jZ‖+2√j(‖Z‖‖C_jZ‖)^{1/2}` (`gr_layer_star`). Under the
coarse input (gr-coarse-in) `‖Z‖+√n‖C_jZ‖≤F` this is at most
`F/√n+2√jFn^{-1/4}` (`gr_layer_star_coarse`). Here `C_j=cSum C^T` and
`C_j^*=cSum C`.
-/

namespace SlabHeat3D
open Matrix Finset Function Tensor
open scoped InnerProductSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

theorem cSum_drift_split {U : Matrix I I ℝ} (hu : Uᵀ=U) {j : ℕ} (Z : Ten J j) :
    cSum (energyDriftMatrix U) Z=-(cSum (energyDriftMatrix U)ᵀ Z)-(2:ℝ) • ∑ l,legOp (faceGamma (n:=n) (M:=M)) l Z := by
  have hC : energyDriftMatrix U=(-2:ℝ) • faceGamma-(energyDriftMatrix U)ᵀ := by
    rw [← drift_add_transpose hu]; abel
  conv_lhs => rw [hC]
  simp only [cSum,ContinuousLinearMap.sum_apply,sub_eq_add_neg,legOp_add,← neg_smul,
    legOp_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,sum_add_distrib,smul_sum]
  have : ∀ l : Fin j,legOp (-(energyDriftMatrix U)ᵀ) l Z=-(legOp (energyDriftMatrix U)ᵀ l Z) := by
    intro l
    rw [show -(energyDriftMatrix U)ᵀ=(-1:ℝ) • (energyDriftMatrix U)ᵀ by simp,legOp_smul]
    simp
  simp only [this,sum_neg_distrib,neg_smul]
  abel

theorem sum_le_sqrt_card {j : ℕ} (a : Fin j → ℝ) :
    ∑ l,a l ≤ Real.sqrt j*Real.sqrt (∑ l,a l^2) := by
  rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
  apply Real.le_sqrt_of_sq_le
  have := sq_sum_le_card_mul_sum_sq (s:=univ) (f:=a)
  simpa using this

/-- **le:gr-layer, the `C_j^*` bound**:
`‖C_j^*Z‖≤‖C_jZ‖+2√j(‖Z‖‖C_jZ‖)^{1/2}`. -/
theorem gr_layer_star (hn : 0<n) {U : Matrix I I ℝ} (hu : Uᵀ=U) {j : ℕ} (Z : Ten J j) :
    ‖cSum (energyDriftMatrix U) Z‖ ≤ ‖cSum (energyDriftMatrix U)ᵀ Z‖+
      2*Real.sqrt j*Real.sqrt (‖Z‖*‖cSum (energyDriftMatrix U)ᵀ Z‖) := by
  rw [cSum_drift_split hu]
  have h1 : ‖∑ l,legOp (faceGamma (n:=n) (M:=M)) l Z‖ ≤
      Real.sqrt j*Real.sqrt (‖Z‖*‖cSum (energyDriftMatrix U)ᵀ Z‖) :=
    (norm_sum_le _ _).trans ((sum_le_sqrt_card _).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (gr_layer_first hn hu Z)) (Real.sqrt_nonneg _)))
  calc ‖-(cSum (energyDriftMatrix U)ᵀ Z)-(2:ℝ) • ∑ l,legOp (faceGamma (n:=n) (M:=M)) l Z‖
      ≤ ‖-(cSum (energyDriftMatrix U)ᵀ Z)‖+‖(2:ℝ) • ∑ l,legOp (faceGamma (n:=n) (M:=M)) l Z‖ := norm_sub_le _ _
    _ = ‖cSum (energyDriftMatrix U)ᵀ Z‖+2*‖∑ l,legOp (faceGamma (n:=n) (M:=M)) l Z‖ := by
        rw [norm_neg,norm_smul]; norm_num
    _ ≤ _ := by nlinarith

/-- **le:gr-layer, the `C_j^*` bound under the coarse input**
`‖Z‖+√n‖C_jZ‖≤F`: `‖C_j^*Z‖≤F/√n+2√jFn^{-1/4}`. -/
theorem gr_layer_star_coarse (hn : 0<n) {U : Matrix I I ℝ} (hu : Uᵀ=U) {j : ℕ} (Z : Ten J j) {F : ℝ}
    (hF : ‖Z‖+Real.sqrt n*‖cSum (energyDriftMatrix U)ᵀ Z‖ ≤ F) :
    ‖cSum (energyDriftMatrix U) Z‖ ≤ F/Real.sqrt n+2*Real.sqrt j*F*(Real.sqrt (Real.sqrt n))⁻¹ := by
  set a := ‖cSum (energyDriftMatrix U)ᵀ Z‖
  have hs : 0<Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have ha : a ≤ F/Real.sqrt n := by
    rw [le_div_iff₀ hs]; nlinarith [norm_nonneg Z]
  have hz : ‖Z‖ ≤ F := by nlinarith [norm_nonneg (cSum (energyDriftMatrix U)ᵀ Z)]
  have hF0 : 0 ≤ F := (norm_nonneg Z).trans hz
  have hq : Real.sqrt (‖Z‖*a) ≤ F*(Real.sqrt (Real.sqrt n))⁻¹ := by
    have hq0 : 0<Real.sqrt (Real.sqrt n) := Real.sqrt_pos.mpr hs
    have e : (F*(Real.sqrt (Real.sqrt n))⁻¹)^2=F*(F/Real.sqrt n) := by
      rw [mul_pow,inv_pow,Real.sq_sqrt hs.le]; ring
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [e]
    exact mul_le_mul hz ha (norm_nonneg _) hF0
  have := gr_layer_star hn hu Z
  calc ‖cSum (energyDriftMatrix U) Z‖ ≤ a+2*Real.sqrt j*Real.sqrt (‖Z‖*a) := this
    _ ≤ F/Real.sqrt n+2*Real.sqrt j*(F*(Real.sqrt (Real.sqrt n))⁻¹) := by
        gcongr
    _ = _ := by ring

end

end SlabHeat3D
