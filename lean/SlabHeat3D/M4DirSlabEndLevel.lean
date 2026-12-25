import SlabHeat3D.M4DirSlabInterval

/-!
# M4, pr:dir-energy: the endpoint inequalities of one level

The endpoint hypotheses `h1`, `h0` of `slab_interval` at level `i`, with `z_i=‖\hat Z_i‖^2` the factorial
norm: the level weight is `c_iW` with `c_i^{j}=w_i^2` (`src_scale` turns its reading into `⟨W^{\otimes}\hat Z,\hat Z⟩`),
`W` is the corrected weight `W_n` or the return weight `W_s`, and the endpoint comparison is made for `W_s`
(`slab_end_lower`, `slab_end_upper`); the difference `W_n-W_s` is paid by `pair_sub_weight`.
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor EulerSum
open scoped BigOperators Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)

/-- **The lower endpoint of one level.** -/
theorem end_level_lower {j : ℕ} {c w q ξ A cw : ℝ} (hcw : c^j=w^2) (W Ws : Matrix J J ℝ) (Z : Ten J j)
    (hξ : 0 ≤ 1+ξ) (hq : 1+ξ ≤ q) (h0cw : 0 ≤ cw) (hW : ‖W‖ ≤ cw) (hWs : ‖Ws‖ ≤ cw)
    (hlow : q^j*‖w • Z‖^2-A ≤ inner ℝ (prodOp (fun _ => Ws) (w • Z)) (w • Z)) :
    (1+ξ)^j*‖w • Z‖^2-(A+j*‖W-Ws‖*cw^(j-1)*‖w • Z‖*‖w • Z‖) ≤ inner ℝ (prodOp (fun _ => c • W) Z) Z := by
  rw [show inner ℝ (prodOp (fun _ => c • W) Z) Z=inner ℝ (prodOp (fun _ => W) (w • Z)) (w • Z) from src_scale hcw W Z Z]
  have hd := (abs_le.mp (pair_sub_weight h0cw hW hWs (w • Z) (w • Z))).1
  have hp : (1+ξ)^j ≤ q^j := pow_le_pow_left₀ hξ hq j
  have hm : (1+ξ)^j*‖w • Z‖^2 ≤ q^j*‖w • Z‖^2 := mul_le_mul_of_nonneg_right hp (sq_nonneg _)
  linarith only [hd,hm,hlow]

/-- **The upper endpoint of one level.** -/
theorem end_level_upper {j : ℕ} {c w q ξ A cw : ℝ} (hcw : c^j=w^2) (W Ws : Matrix J J ℝ) (Z : Ten J j)
    (hq0 : 0 ≤ q) (hq : q ≤ 1-ξ) (h0cw : 0 ≤ cw) (hW : ‖W‖ ≤ cw) (hWs : ‖Ws‖ ≤ cw)
    (hup : inner ℝ (prodOp (fun _ => Ws) (w • Z)) (w • Z) ≤ q^j*‖w • Z‖^2+A) :
    inner ℝ (prodOp (fun _ => c • W) Z) Z ≤ (1-ξ)^j*‖w • Z‖^2+(A+j*‖W-Ws‖*cw^(j-1)*‖w • Z‖*‖w • Z‖) := by
  rw [show inner ℝ (prodOp (fun _ => c • W) Z) Z=inner ℝ (prodOp (fun _ => W) (w • Z)) (w • Z) from src_scale hcw W Z Z]
  have hd := (abs_le.mp (pair_sub_weight h0cw hW hWs (w • Z) (w • Z))).2
  have hp : q^j ≤ (1-ξ)^j := pow_le_pow_left₀ hq0 hq j
  have hm : q^j*‖w • Z‖^2 ≤ (1-ξ)^j*‖w • Z‖^2 := mul_le_mul_of_nonneg_right hp (sq_nonneg _)
  linarith only [hd,hm,hup]

end
end SlabHeat3D
