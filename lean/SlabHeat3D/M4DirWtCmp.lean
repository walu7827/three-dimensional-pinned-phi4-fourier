import SlabHeat3D.M4DirLevels

/-!
# M4, pr:dir-energy: changing the weight on the tensor

The energy uses the corrected weight `S+\frac1n\mathrm{sym}K` of le:dir-transport (MPS: "须把修正 `H/n`
并入权，差 `O(1/n)`，对 pr:dir-energy 无害"), while the two lines of le:dir-return are read with the
weight of eq:dir-S. With all one-leg factors bounded by `c≥1`,
`‖⊗_hT_h-⊗_hT'_h‖≤(\sum_h‖T_h-T'_h‖)c^{j-1}` (`prodOp_sub_norm`), so
`|W_h^{S_1}(X)-W_h^{S_2}(X)|≤j\,c^{j-1}‖S_1-S_2‖‖X‖‖Z‖^2` (`wLeg_sub_norm`).
-/

namespace SlabHeat3D
open Finset Function Tensor Matrix FiniteMin
open scoped Matrix.Norms.L2Operator

variable {J : Type} [Fintype J] [DecidableEq J] {j : ℕ}

theorem prodOp_update_one_norm (T : Fin j → Matrix J J ℝ) {c : ℝ} (hc : 0 ≤ c) (hT : ∀ h,‖T h‖ ≤ c) (a : Fin j)
    (W : Ten J j) : ‖prodOp (update T a 1) W‖ ≤ c^(j-1)*‖W‖ := by
  have k := prodOp_norm_le (update T a 1) (c:=update (fun _ => c) a 1)
    (fun r => by by_cases e : r=a
                 · subst e; simp
                 · simp [update_of_ne e,hc])
    (fun r => by by_cases e : r=a
                 · subst e; simpa using mat_norm_one_le
                 · simp [update_of_ne e,hT]) W
  have e : (∏ r,update (fun _ => c) a (1:ℝ) r)=c^(j-1) := by
    rw [prod_update_of_mem (mem_univ a),one_mul,prod_const,card_sdiff,card_univ,Fintype.card_fin]
    · simp
  rwa [e] at k

theorem legOp_norm_mat (A : Matrix J J ℝ) (a : Fin j) (W : Ten J j) : ‖legOp A a W‖ ≤ ‖A‖*‖W‖ := by
  rw [legOp_eq_prodOp]
  have k := prodOp_norm_le (update (fun _ => (1 : Matrix J J ℝ)) a A) (c:=update (fun _ => (1:ℝ)) a ‖A‖)
    (fun r => by by_cases e : r=a
                 · subst e; simp
                 · simp [update_of_ne e])
    (fun r => by by_cases e : r=a
                 · subst e; simp
                 · simpa [update_of_ne e] using mat_norm_one_le) W
  have e : (∏ r,update (fun _ => (1:ℝ)) a ‖A‖ r)=‖A‖ := by
    rw [prod_update_of_mem (mem_univ a),prod_const_one,mul_one]
  rwa [e] at k

/-- **Telescoping the tensor weight.** -/
theorem prodOp_sub_norm (T T' : Fin j → Matrix J J ℝ) {c : ℝ} (hc : 0 ≤ c) (hT : ∀ h,‖T h‖ ≤ c)
    (hT' : ∀ h,‖T' h‖ ≤ c) (W : Ten J j) :
    ‖prodOp T W-prodOp T' W‖ ≤ (∑ h,‖T h-T' h‖)*c^(j-1)*‖W‖ := by
  classical
  set Ts : Finset (Fin j) → Fin j → Matrix J J ℝ := fun s h => if h ∈ s then T h else T' h
  have hb : ∀ s h,‖Ts s h‖ ≤ c := fun s h => by simp only [Ts]; split_ifs; exacts [hT h,hT' h]
  have key : ∀ s : Finset (Fin j),‖prodOp (Ts s) W-prodOp T' W‖ ≤ (∑ h ∈ s,‖T h-T' h‖)*c^(j-1)*‖W‖ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have : Ts ∅=T' := funext fun h => by simp [Ts]
      rw [this,sub_self,norm_zero]; simp
    | insert a s ha ih =>
      have e1 : Ts (insert a s)=update (Ts s) a (T a) := funext fun h => by
        by_cases e : h=a
        · subst e; simp [Ts]
        · simp [Ts,e]
      have e2 : Ts s=update (Ts s) a (T' a) := funext fun h => by
        by_cases e : h=a
        · subst e; simp [Ts,ha]
        · simp [update_of_ne e]
      have d : prodOp (Ts (insert a s)) W-prodOp (Ts s) W=prodOp (update (Ts s) a 1) (legOp (T a-T' a) a W) := by
        rw [e1]; nth_rewrite 2 [e2]
        rw [prodOp_update_eq,prodOp_update_eq (Ts s) a (T' a),ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.comp_apply,← map_sub,legOp_sub,ContinuousLinearMap.sub_apply]
      have hd : ‖prodOp (Ts (insert a s)) W-prodOp (Ts s) W‖ ≤ ‖T a-T' a‖*c^(j-1)*‖W‖ := by
        rw [d]
        refine (prodOp_update_one_norm (Ts s) hc (hb s) a _).trans ?_
        have := legOp_norm_mat (T a-T' a) a W
        have : 0 ≤ c^(j-1) := pow_nonneg hc _
        nlinarith
      have := norm_sub_le_norm_sub_add_norm_sub (prodOp (Ts (insert a s)) W) (prodOp (Ts s) W) (prodOp T' W)
      rw [sum_insert ha]
      nlinarith
  have : Ts univ=T := funext fun h => by simp [Ts]
  simpa [this] using key univ

/-- **Changing the weight in a one-leg reading.** -/
theorem wLeg_sub_norm {S1 S2 : Matrix J J ℝ} {c : ℝ} (hc : 0 ≤ c) (h1 : ‖S1‖ ≤ c) (h2 : ‖S2‖ ≤ c) (hc1 : 1 ≤ c)
    (a : Fin j) (X : Matrix J J ℝ) (Z : Ten J j) :
    |wLeg S1 a X Z-wLeg S2 a X Z| ≤ j*c^(j-1)*‖S1-S2‖*‖X‖*‖Z‖^2 := by
  unfold wLeg
  rw [← inner_sub_left]
  refine (abs_real_inner_le_norm _ _).trans ?_
  have k := prodOp_sub_norm (update (fun _ => S1) a 1) (update (fun _ => S2) a 1) hc
    (fun h => by by_cases e : h=a
                 · subst e; simpa using mat_norm_one_le.trans hc1
                 · simpa [update_of_ne e] using h1)
    (fun h => by by_cases e : h=a
                 · subst e; simpa using mat_norm_one_le.trans hc1
                 · simpa [update_of_ne e] using h2) (legOp X a Z)
  have hs : ∑ h,‖update (fun _ => S1) a 1 h-update (fun _ => S2) a 1 h‖ ≤ j*‖S1-S2‖ := by
    calc _ ≤ ∑ _h : Fin j,‖S1-S2‖ := sum_le_sum fun h _ => by
            by_cases e : h=a
            · subst e; simp
            · simp [update_of_ne e]
      _=_ := by simp
  have hl := legOp_norm_mat X a Z
  have : 0 ≤ c^(j-1) := pow_nonneg hc _
  have hn : ‖prodOp (update (fun _ => S1) a 1) (legOp X a Z)-prodOp (update (fun _ => S2) a 1) (legOp X a Z)‖ ≤
      j*‖S1-S2‖*c^(j-1)*(‖X‖*‖Z‖) :=
    k.trans (mul_le_mul (mul_le_mul_of_nonneg_right hs this) hl (norm_nonneg _) (by positivity))
  exact (mul_le_mul_of_nonneg_right hn (norm_nonneg Z)).trans (le_of_eq (by ring))

end SlabHeat3D
