import SlabHeat3D.M4ThetaSlot

/-!
# M4: the first bound of le:gr-layer

growing.tex, le:gr-layer: "`∑_i‖(Γ_p)_iZ‖²≤n^{-1/2+o(1)}`. The first bound is
`-Re⟨Z,𝖢_jZ⟩`" — "the real part of `C^T` is minus the face momentum projection
`Γ_p`" (le:gr-V). With `U` symmetric, `C+C^T=-2Γ_p`, `Γ_p=diag(0,friction)`;
for `n≥1` the friction is `0` or `1`, so `Γ_p` is an orthogonal projection and
`∑_i‖(Γ_p)_iZ‖²=-⟨Z,𝖢_jZ⟩≤‖Z‖‖𝖢_jZ‖`. With (gr-coarse-in),
`‖Z‖+√n‖𝖢_jZ‖≤` coarse factor, this is `n^{-1/2}` times a coarse factor.
-/

namespace SlabHeat3D
open Matrix Finset Function Tensor
open scoped InnerProductSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

/-- The face momentum projection `Γ_p` in energy coordinates. -/
def faceGamma : Matrix J J ℝ := fromBlocks 0 0 0 (diagonal (friction (n:=n) (M:=M)))

theorem faceGamma_symm : (faceGamma (n:=n) (M:=M))ᵀ=faceGamma := by
  simp [faceGamma,fromBlocks_transpose]

/-- `C+C^T=-2Γ_p` for the energy drift with `U` symmetric. -/
theorem drift_add_transpose {U : Matrix I I ℝ} (hu : Uᵀ=U) :
    (energyDriftMatrix U)ᵀ+energyDriftMatrix U=(-2:ℝ) • faceGamma := by
  have e : ∀ i j : I,U j i=U i j := fun i j => congrArg (fun V => V i j) hu
  ext a b
  cases a <;> cases b <;>
    simp [energyDriftMatrix,faceGamma,fromBlocks,transpose_apply,e,diagonal_apply] <;>
    first | ring | skip
  all_goals
    rename_i a b
    by_cases h : b=a
    · subst h; simp; ring
    · simp [h,Ne.symm h]

theorem friction_sq (hn : 0<n) (s : I) : friction s*friction s=friction s := by
  have h : (0:Fin (n+1)) ≠ Fin.last n := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  unfold friction
  by_cases h0 : s.1=0
  · have : s.1 ≠ Fin.last n := h0 ▸ h
    simp [h0,this,show n ≠ 0 by omega]
  · by_cases h1 : s.1=Fin.last n <;> simp [h0,h1,show n ≠ 0 by omega]

theorem faceGamma_idem (hn : 0<n) : (faceGamma (n:=n) (M:=M))*faceGamma=faceGamma := by
  simp only [faceGamma,fromBlocks_multiply,zero_mul,mul_zero,add_zero,diagonal_mul_diagonal,
    friction_sq hn,zero_add]

/-- **The dissipation identity**: `∑_i⟨(Γ_p)_iZ,Z⟩=-⟨𝖢_jZ,Z⟩`. -/
theorem layer_dissipation {U : Matrix I I ℝ} (hu : Uᵀ=U) {j : ℕ} (Z : Ten J j) :
    ∑ l,⟪legOp faceGamma l Z,Z⟫_ℝ=-⟪cSum (energyDriftMatrix U)ᵀ Z,Z⟫_ℝ := by
  simp only [cSum,ContinuousLinearMap.sum_apply,sum_inner,← sum_neg_distrib]
  refine sum_congr rfl fun l _ => ?_
  have h1 : ⟪legOp (energyDriftMatrix U)ᵀ l Z,Z⟫_ℝ=⟪legOp (energyDriftMatrix U) l Z,Z⟫_ℝ := by
    rw [inner_legOp,real_inner_comm,transpose_transpose]
  have h2 : ⟪legOp ((energyDriftMatrix U)ᵀ+energyDriftMatrix U) l Z,Z⟫_ℝ=
      (-2:ℝ)*⟪legOp faceGamma l Z,Z⟫_ℝ := by
    rw [drift_add_transpose hu,legOp_smul,ContinuousLinearMap.smul_apply,real_inner_smul_left]
  rw [legOp_add,ContinuousLinearMap.add_apply,inner_add_left,h1] at h2
  linarith

/-- For `n≥1`, `⟨(Γ_p)_iZ,Z⟩=‖(Γ_p)_iZ‖²`. -/
theorem inner_faceGamma (hn : 0<n) {j : ℕ} (l : Fin j) (Z : Ten J j) :
    ⟪legOp faceGamma l Z,Z⟫_ℝ=‖legOp (faceGamma (n:=n) (M:=M)) l Z‖^2 := by
  have e : legOp (faceGamma (n:=n) (M:=M)) l Z=legOp faceGamma l (legOp faceGamma l Z) := by
    rw [← ContinuousLinearMap.comp_apply,legOp_mul,faceGamma_idem hn]
  conv_lhs => rw [e]
  rw [inner_legOp,faceGamma_symm,real_inner_self_eq_norm_sq]

/-- **The first bound of le:gr-layer**: `∑_i‖(Γ_p)_iZ‖²≤‖Z‖‖𝖢_jZ‖`. -/
theorem gr_layer_first (hn : 0<n) {U : Matrix I I ℝ} (hu : Uᵀ=U) {j : ℕ} (Z : Ten J j) :
    ∑ l,‖legOp (faceGamma (n:=n) (M:=M)) l Z‖^2 ≤ ‖Z‖*‖cSum (energyDriftMatrix U)ᵀ Z‖ := by
  have e := layer_dissipation hu Z
  simp only [inner_faceGamma hn] at e
  rw [e]
  refine (neg_le_abs _).trans ?_
  rw [real_inner_comm]
  exact abs_real_inner_le_norm _ _

end

end SlabHeat3D
