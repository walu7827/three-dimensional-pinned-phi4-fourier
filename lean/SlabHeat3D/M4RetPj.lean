import SlabHeat3D.M4RetLine1W

/-!
# M4: le:dir-return, first line, `𝒫_j` in place of `D_T`

directional.tex, proof of le:dir-return: "The same treatment of `𝒫_j` ... leaves the real part `-λa`, with
periodic approximation and tail". The difference `𝒫_jZ-∑_hD_{T,h}Z` (bounded by `gr_shift_second`) is
paired with `𝒮Z` by the Cauchy–Schwarz inequality of the weight:
`|⟨𝒮Z,W⟩|≤\frac θ2N^S+\frac1{2θ}(3/2)^j‖W‖^2` (`S_pair_le`), so it costs `θN^S` and an additive error
(`ret_swap`).
-/

namespace SlabHeat3D
open Finset Matrix Function Tensor

variable {J : Type*} [Fintype J] [DecidableEq J] {j : ℕ}

theorem prodOp_smul_one (c : ℝ) (K : Ten J j) : prodOp (fun _ => c • (1 : Matrix J J ℝ)) K=c^j • K := by
  ext a
  simp only [prodOp_apply,PiLp.smul_apply,smul_eq_mul]
  have e : ∀ b : Fin j → J,(∏ h,(c • (1 : Matrix J J ℝ)) (a h) (b h))=if a=b then c^j else 0 := by
    intro b
    by_cases hab : a=b
    · subst hab; simp [Matrix.smul_apply,prod_const,card_univ,Fintype.card_fin]
    · rw [if_neg hab]
      obtain ⟨h,hh⟩ : ∃ h,a h ≠ b h := by
        by_contra hc; push Not at hc; exact hab (funext hc)
      exact prod_eq_zero (mem_univ h) (by simp [Matrix.smul_apply,Matrix.one_apply_ne hh])
  simp only [e,ite_mul,zero_mul,sum_ite_eq,mem_univ,if_true]

/-- The weighted Cauchy–Schwarz inequality. -/
theorem S_pair_le {S : Matrix J J ℝ} (hP : S.PosSemidef) (hup : ((3/2:ℝ) • (1 : Matrix J J ℝ)-S).PosSemidef)
    {θ : ℝ} (hθ : 0<θ) (Z W : Ten J j) :
    |inner ℝ (prodOp (fun _ => S) Z) W| ≤ (θ/2)*inner ℝ (prodOp (fun _ => S) Z) Z+(1/(2*θ))*((3/2)^j*‖W‖^2) := by
  obtain ⟨T,hT⟩ := psd_factor hP
  have key : ∀ X Y : Ten J j,inner ℝ (prodOp (fun _ => S) X) Y=inner ℝ (prodOp (fun _ => T) X) (prodOp (fun _ => T) Y) := by
    intro X Y
    have : prodOp (fun _ : Fin j => S)=(prodOp (fun _ : Fin j => Tᵀ)).comp (prodOp (fun _ : Fin j => T)) := by rw [prodOp_comp,hT]
    rw [this,ContinuousLinearMap.comp_apply,inner_prodOp]
    simp only [transpose_transpose]
  rw [key,key Z Z,real_inner_self_eq_norm_sq]
  have cs := abs_real_inner_le_norm (prodOp (fun _ => T) Z) (prodOp (fun _ => T) W)
  have hW : ‖prodOp (fun _ => T) W‖^2 ≤ (3/2)^j*‖W‖^2 := by
    rw [← real_inner_self_eq_norm_sq,← key]
    have m := prodOp_mono (A:=fun _ => S) (A':=fun _ => (3/2:ℝ) • (1 : Matrix J J ℝ)) (fun _ => hP) (fun _ => hup) W
    rw [prodOp_smul_one,real_inner_smul_left,real_inner_self_eq_norm_sq] at m
    exact m
  set a := ‖prodOp (fun _ => T) Z‖
  set b := ‖prodOp (fun _ => T) W‖
  have amgm : a*b ≤ (θ/2)*a^2+(1/(2*θ))*b^2 := by
    have : 0 ≤ (θ*a-b)^2 := sq_nonneg _
    have e : (θ/2)*a^2+(1/(2*θ))*b^2-a*b=(θ*a-b)^2/(2*θ) := by field_simp; ring
    have : 0 ≤ (θ*a-b)^2/(2*θ) := by positivity
    linarith
  have : (1/(2*θ))*b^2 ≤ (1/(2*θ))*((3/2)^j*‖W‖^2) := mul_le_mul_of_nonneg_left hW (by positivity)
  linarith

/-- **`𝒫_j` in place of `D_T`.** -/
theorem ret_swap {S D Λ : Matrix J J ℝ} (hP : S.PosSemidef) (hup : ((3/2:ℝ) • (1 : Matrix J J ℝ)-S).PosSemidef)
    {θ : ℝ} (hθ : 0<θ) (Z X : Ten J j) {B : ℝ}
    (hB : |inner ℝ (prodOp (fun _ => S) Z) (cSum D Z)+∑ h,wLeg S h Λ Z| ≤ B) :
    |inner ℝ (prodOp (fun _ => S) Z) X+∑ h,wLeg S h Λ Z| ≤
      B+(θ/2)*inner ℝ (prodOp (fun _ => S) Z) Z+(1/(2*θ))*((3/2)^j*‖X-cSum D Z‖^2) := by
  have p := S_pair_le hP hup hθ Z (X-cSum D Z)
  rw [inner_sub_right] at p
  have e : inner ℝ (prodOp (fun _ => S) Z) X+∑ h,wLeg S h Λ Z=
      (inner ℝ (prodOp (fun _ => S) Z) (cSum D Z)+∑ h,wLeg S h Λ Z)+
        (inner ℝ (prodOp (fun _ => S) Z) X-inner ℝ (prodOp (fun _ => S) Z) (cSum D Z)) := by ring
  rw [e]
  exact (abs_add_le _ _).trans (by linarith)

end SlabHeat3D
