import SlabHeat3D.M4DirKc
import SlabHeat3D.M4DirRetAlg
import SlabHeat3D.M4InsSwitch

/-!
# M4: the lower bound of the corrected weight and the switched level inequality

The leg-by-leg reading of `ins_switch` needs `W_h(1)\le wN^S` for the weight of the level
inequality. For `S_s` this is `wLeg_one_le` (`S_s\ge\frac12`); the corrected weight
`S_n=S_s+n^{-1}\mathrm{sym}K_c` of `level_slab` satisfies `‖S_n-S_s‖\le κ_e/n`, so `S_n\ge\frac14` once
`κ_e/n\le\frac14` (`bil_Sn_lower`) and then `W_h(1)\le4N^{S_n}` (`wLeg_le_of_lower`).
`level_ins_switch`: a level inequality with the insertion pairing `X` and margin `ξ` gives the same
inequality with `X'` and margin `ξ/2`, when `|X'-X|\le E+jκN` and `2b_0κ\le ξ/2`.
-/

namespace SlabHeat3D
open Finset Matrix Tensor EulerSum Function
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

theorem wLeg_le_of_lower {j : ℕ} {S : Matrix J J ℝ} (hS : S.PosSemidef) {μ : ℝ} (hμ : 0<μ)
    (hlow : ∀ v : J → ℝ,μ*∑ x,v x^2 ≤ bil S v v) (h : Fin j) (Z : Ten J j) :
    wLeg S h 1 Z ≤ (1/μ)*inner ℝ (prodOp (fun _ => S) Z) Z := by
  have L := leg_lift (fun _ => S) (fun _ => hS) h (μ • (1 : Matrix J J ℝ)) S (fun v => by
    rw [bil_smul,bil_one_sq]; exact hlow v) Z
  have e1 : inner ℝ (prodOp (update (fun _ => S) h 1) (legOp (μ • (1 : Matrix J J ℝ)) h Z)) Z=μ*wLeg S h 1 Z :=
    wLeg_smul S h μ 1 Z
  have e2 : inner ℝ (prodOp (update (fun _ => S) h 1) (legOp S h Z)) Z=inner ℝ (prodOp (fun _ => S) Z) Z := by
    have := congrArg (fun F => F Z) (prodOp_update_eq (fun _ => S) h S)
    simp only [ContinuousLinearMap.comp_apply,update_eq_self] at this
    rw [← this]
  rw [e1,e2] at L
  rw [one_div,← div_eq_inv_mul,le_div_iff₀ hμ]; linarith

theorem bil_half_lower {S : Matrix J J ℝ} (hS2 : (S-(1/2:ℝ) • (1 : Matrix J J ℝ)).PosSemidef) (v : J → ℝ) :
    (1/2)*∑ x,v x^2 ≤ bil S v v := by
  have := hS2.dotProduct_mulVec_nonneg v
  have e : star v ⬝ᵥ ((S-(1/2:ℝ) • (1 : Matrix J J ℝ)) *ᵥ v)=bil S v v-(1/2)*∑ x,v x^2 := by
    have := bil_sub S ((1/2:ℝ) • (1 : Matrix J J ℝ)) v v
    rw [bil_smul,bil_one_sq] at this
    rw [← this]; simp only [bil,dotProduct,mulVec,star_trivial,mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun z _ => by ring
  linarith

/-- **`S_n\ge\frac14`** when `S_s\ge\frac12` and `‖S_n-S_s‖\le\frac14`. -/
theorem bil_Sn_lower {Ss Sn : Matrix J J ℝ} (hS2 : (Ss-(1/2:ℝ) • (1 : Matrix J J ℝ)).PosSemidef)
    (hd : ‖Sn-Ss‖ ≤ 1/4) (v : J → ℝ) : (1/4)*∑ x,v x^2 ≤ bil Sn v v := by
  have h1 := bil_half_lower hS2 v
  have h2 := bil_abs_le_opn (Sn-Ss) v
  rw [bil_sub] at h2
  have h3 : ‖Sn-Ss‖*∑ x,v x^2 ≤ (1/4)*∑ x,v x^2 :=
    mul_le_mul_of_nonneg_right hd (sum_nonneg fun x _ => sq_nonneg _)
  have := (abs_le.1 h2).1
  linarith

/-- **The level inequality with the switched insertions.** -/
theorem level_ins_switch {A X X' N R E b0 ξ κ j : ℝ} (h : A+2*b0*X ≤ -ξ*j*N+R) (hX : |X'-X| ≤ E+j*κ*N)
    (hb0 : 0 ≤ b0) (hN : 0 ≤ N) (hj : 0 ≤ j) (hκ : 2*b0*κ ≤ ξ/2) :
    A+2*b0*X' ≤ -(ξ/2)*j*N+(R+2*b0*E) := by
  have h1 : X'-X ≤ E+j*κ*N := (abs_le.1 hX).2
  have h2 : 2*b0*(X'-X) ≤ 2*b0*(E+j*κ*N) := mul_le_mul_of_nonneg_left h1 (by linarith)
  have h3 : 2*b0*κ*(j*N) ≤ ξ/2*(j*N) := mul_le_mul_of_nonneg_right hκ (mul_nonneg hj hN)
  nlinarith

end
end SlabHeat3D
