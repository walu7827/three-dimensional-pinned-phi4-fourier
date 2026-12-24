import SlabHeat3D.M4RetRise

/-!
# M4: le:dir-return, second line, the weighted newest term

directional.tex, proof of le:dir-return: "Every output leg now carries a factor `S`, each with
exponential row and column sums bounded by a fixed constant ... errors paid in operator norm on the
marked leg multiply `‖Y_h‖^2` directly". Here: `‖⊗_hT_h‖≤∏_h‖T_h‖` (`prodOp_norm_le`), and the
near-time comparison of the weighted newest term with `∑_hS_{≠h}(KU^*)_h` costs `‖S‖^{j-1}` times the
unweighted one (`tOp_near_S`).
-/

namespace SlabHeat3D
open Finset Function Tensor Matrix
open scoped Matrix.Norms.L2Operator

section gen
variable {J : Type} [Fintype J] [DecidableEq J] {j : ℕ}

theorem prodOp_scalars (c : Fin j → ℝ) (K : Ten J j) :
    prodOp (fun h => c h • (1 : Matrix J J ℝ)) K=(∏ h,c h) • K := by
  ext a
  simp only [prodOp_apply,PiLp.smul_apply,smul_eq_mul]
  have e : ∀ b : Fin j → J,(∏ h,(c h • (1 : Matrix J J ℝ)) (a h) (b h))=if a=b then ∏ h,c h else 0 := by
    intro b
    by_cases hab : a=b
    · subst hab; simp [Matrix.smul_apply]
    · rw [if_neg hab]
      obtain ⟨h,hh⟩ : ∃ h,a h ≠ b h := by
        by_contra hc; push Not at hc; exact hab (funext hc)
      exact prod_eq_zero (mem_univ h) (by simp [Matrix.smul_apply,Matrix.one_apply_ne hh])
  simp only [e,ite_mul,zero_mul,sum_ite_eq,mem_univ,if_true]

theorem bil_transpose_mul_self (T : Matrix J J ℝ) (v : J → ℝ) :
    bil (Tᵀ*T) v v=∑ x,(T *ᵥ v) x^2 := by
  rw [bil_dot,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_transpose]
  simp only [dotProduct,sq]

/-- **`‖⊗_hT_h‖≤∏_h‖T_h‖`.** -/
theorem prodOp_norm_le (T : Fin j → Matrix J J ℝ) {c : Fin j → ℝ} (hc : ∀ h,0 ≤ c h) (hT : ∀ h,‖T h‖ ≤ c h)
    (W : Ten J j) : ‖prodOp T W‖ ≤ (∏ h,c h)*‖W‖ := by
  have e : ‖prodOp T W‖^2=inner ℝ (prodOp (fun h => (T h)ᵀ*T h) W) W := by
    rw [← real_inner_self_eq_norm_sq,real_inner_comm,inner_prodOp,← ContinuousLinearMap.comp_apply,prodOp_comp,
      real_inner_comm]
  have m := prodOp_mono (A:=fun h => (T h)ᵀ*T h) (A':=fun h => (c h)^2 • (1 : Matrix J J ℝ))
    (fun h => by
      have := Matrix.posSemidef_conjTranspose_mul_self (T h)
      rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this)
    (fun h => psd_of_bil (by rw [Matrix.transpose_sub,Matrix.transpose_smul,Matrix.transpose_one,
        Matrix.transpose_mul,Matrix.transpose_transpose]) fun v => by
      rw [bil_sub,bil_smul,bil_one_sq,bil_transpose_mul_self]
      have a := sq_mulVec_opn (T h) v
      have b : ‖T h‖^2 ≤ (c h)^2 := pow_le_pow_left₀ (norm_nonneg _) (hT h) 2
      have : 0 ≤ ∑ x,v x^2 := sum_nonneg fun x _ => sq_nonneg _
      nlinarith) W
  rw [prodOp_scalars,real_inner_smul_left,real_inner_self_eq_norm_sq,← e] at m
  have hP : 0 ≤ ∏ h,c h := prod_nonneg fun h _ => hc h
  have : ‖prodOp T W‖^2 ≤ ((∏ h,c h)*‖W‖)^2 := by
    rw [mul_pow,← prod_pow]; exact m
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num)).mp this

theorem mat_norm_one_le : ‖(1 : Matrix J J ℝ)‖ ≤ 1 := by
  have e := Matrix.l2_opNorm_conjTranspose_mul_self (1 : Matrix J J ℝ)
  rw [Matrix.conjTranspose_one,one_mul] at e
  have := norm_nonneg (1 : Matrix J J ℝ)
  nlinarith

theorem prodOp_update_norm (S : Matrix J J ℝ) {cS : ℝ} (hcS : 0 ≤ cS) (hS : ‖S‖ ≤ cS) (h : Fin j) (W : Ten J j) :
    ‖prodOp (update (fun _ => S) h 1) W‖ ≤ cS^(j-1)*‖W‖ := by
  have k := prodOp_norm_le (update (fun _ => S) h 1) (c:=update (fun _ => cS) h 1)
    (fun r => by by_cases e : r=h
                 · subst e; simp
                 · simp [update_of_ne e,hcS])
    (fun r => by by_cases e : r=h
                 · subst e; simpa using mat_norm_one_le
                 · simp [update_of_ne e,hS]) W
  have e : (∏ r,update (fun _ => cS) h (1:ℝ) r)=cS^(j-1) := by
    rw [prod_update_of_mem (mem_univ h),one_mul,prod_const,card_sdiff,card_univ,Fintype.card_fin]
    · simp
  rwa [e] at k

end gen

section slab
variable {n M : ℕ} [NeZero M]

/-- **The weighted near-time comparison**:
`‖𝖳(K,SU(τ))Z-∑_hS_{≠h}(KU(τ)^*)_hZ‖≤j‖S‖^{j-1}κ(√(2τ‖Z‖‖𝖢Z‖)+τ‖𝖢Z‖)`. -/
theorem tOp_near_S (hn : 0<n) {U : Matrix (Site n M) (Site n M) ℝ} (hu : Uᵀ=U) {j : ℕ}
    (K S : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) {κ cS : ℝ} (hκ : 0 ≤ κ) (hcS : 0 ≤ cS)
    (hS : ‖S‖ ≤ cS) (hK : ∀ v : SlabCoord (Site n M) → ℝ,∑ c,(∑ s,K c s*v s)^2 ≤ κ^2*∑ c,v c^2)
    {τ : ℝ} (hτ : 0 ≤ τ) (Z : Ten (SlabCoord (Site n M)) j) :
    ‖WithLp.toLp 2 (tOp K (S*FiniteMin.flowMat (energyDriftMatrix U)ᵀ τ) Z.ofLp)-
        ∑ h,prodOp (update (fun _ => S) h (K*(FiniteMin.flowMat (energyDriftMatrix U)ᵀ τ)ᵀ)) Z‖ ≤
      j*(cS^(j-1)*(κ*(Real.sqrt (2*‖Z‖*(τ*‖cSum (energyDriftMatrix U)ᵀ Z‖))+τ*‖cSum (energyDriftMatrix U)ᵀ Z‖))) := by
  set D := (energyDriftMatrix U)ᵀ
  set Φ := FiniteMin.flowMat D τ
  rw [tOp_weight]
  have e2 : ∀ h : Fin j,prodOp (update (fun _ => S) h (K*Φᵀ)) Z=prodOp (update (fun _ => S) h 1) (legOp (K*Φᵀ) h Z) := by
    intro h; rw [prodOp_update_eq]; rfl
  simp_rw [e2]
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have : ∀ h ∈ (univ : Finset (Fin j)),‖prodOp (update (fun _ => S) h 1) (prodOp (update (fun _ => Φ) h K) Z)-
      prodOp (update (fun _ => S) h 1) (legOp (K*Φᵀ) h Z)‖ ≤
      cS^(j-1)*(κ*(Real.sqrt (2*‖Z‖*(τ*‖cSum D Z‖))+τ*‖cSum D Z‖)) := by
    intro h _
    rw [← map_sub]
    refine (prodOp_update_norm S hcS hS h _).trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hcS _))
    have e3 : prodOp (update (fun _ => Φ) h K) Z=WithLp.toLp 2 (genFlow (update (fun _ => Φ) h K) Z.ofLp) := rfl
    rw [e3,genFlow_leg,← legOp_mul,ContinuousLinearMap.comp_apply,← map_sub,← legOp_adjoint]
    exact (norm_legOp_le K h hκ hK _).trans (mul_le_mul_of_nonneg_left (slab_near_inv hn hu h hτ Z) hκ)
  refine (sum_le_sum this).trans ?_
  simp

end slab

end SlabHeat3D
