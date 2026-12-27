import SlabHeat3D.M4DirLevels

/-!
# M4, pr:dir-energy: changing the weight on the tensor

The energy uses the corrected weight `S+\frac1n\mathrm{sym}K` of le:dir-transport (the proof notes: the correction `H/n` is absorbed into the
weight, which changes it by `O(1/n)` and does not affect pr:dir-energy), while the two lines of le:dir-return are read with the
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

/-- **One level of pr:dir-energy, combined.** directional.tex, proof of pr:dir-energy: "The weight
derivative and the harmonic terms give the left-hand side of le:dir-transport; the same-degree work
and the input of the next level are given by le:dir-return … at the last level `\mathcal J(a)\ge0`
allows the main term of the second line to be added to the upper bound. … On each leg the main term
is then the quadratic form, on `Y_h`, of the symbol in le:dir-strict." Inputs: the transport bound
(`hT`, le:dir-transport with the corrected weight `S_n`), the first line (`hF`, read with the
eq:dir-S weight `S_s`), the second line as an upper bound for the rise into the next level (`hS`;
at the last level `Rise=0` and it is the lower bound `\mathcal J(a)\ge0`), the correction against
the commutator of the second line (`hK`), the change of weight in the transport symbol (`hX`) and
(P1) for the main symbol (`hP`). -/
theorem dir_level_combine {Sn Ss Sn' B X1 Q Λ Kt Cm : Matrix J J ℝ} (hSn : Snᵀ=Sn) (Z Pz : Ten J j)
    {n s b0 Rise Fr Et E1 E2 EK EX PB : ℝ} (hb0 : 0 ≤ b0)
    (hT : n*(inner ℝ (prodOp (fun _ => Sn) (cSum B Z)) Z+inner ℝ (prodOp (fun _ => Sn) Z) (cSum B Z))-
      ∑ h,wLeg Sn h Sn' Z ≤ ∑ h,wLeg Sn h (X1+Kt) Z-Fr+Et)
    (hF : |inner ℝ (prodOp (fun _ => Sn) Z) Pz+∑ h,wLeg Ss h Λ Z| ≤ E1)
    (hS : Rise ≤ b0*∑ h,(wLeg Ss h Q Z+wLeg Ss h Cm Z)+E2)
    (hK : ∑ h,wLeg Sn h Kt Z+2*b0*∑ h,wLeg Ss h Cm Z ≤ EK)
    (hX : ∑ h,wLeg Sn h X1 Z ≤ ∑ h,wLeg Ss h X1 Z+EX)
    (hP : ∑ h,wLeg Ss h (X1+(2*b0) • (Q-Λ)) Z ≤ PB) :
    -∑ h,wLeg Sn h Sn' Z+2*inner ℝ (prodOp (fun _ => Sn) Z) ((n:ℝ) • cSum B Z-s • Z)+
        2*b0*inner ℝ (prodOp (fun _ => Sn) Z) Pz+2*Rise ≤
      PB-Fr+Et+2*b0*E1+2*E2+EK+EX-2*s*inner ℝ (prodOp (fun _ => Sn) Z) Z := by
  have e1 : 2*inner ℝ (prodOp (fun _ => Sn) Z) ((n:ℝ) • cSum B Z-s • Z)=
      n*(inner ℝ (prodOp (fun _ => Sn) (cSum B Z)) Z+inner ℝ (prodOp (fun _ => Sn) Z) (cSum B Z))-
        2*s*inner ℝ (prodOp (fun _ => Sn) Z) Z := by
    have : inner ℝ (prodOp (fun _ => Sn) (cSum B Z)) Z=inner ℝ (prodOp (fun _ => Sn) Z) (cSum B Z) := by
      rw [inner_prodOp,real_inner_comm]; simp only [hSn]
    rw [inner_sub_right,inner_smul_right,inner_smul_right,this]; ring
  have eP : ∑ h,wLeg Ss h (X1+(2*b0) • (Q-Λ)) Z=∑ h,wLeg Ss h X1 Z+2*b0*(∑ h,wLeg Ss h Q Z-∑ h,wLeg Ss h Λ Z) := by
    simp only [wLeg_add,wLeg_smul,wLeg_sub,sum_add_distrib,← mul_sum,sum_sub_distrib]
  have eT : ∑ h,wLeg Sn h (X1+Kt) Z=∑ h,wLeg Sn h X1 Z+∑ h,wLeg Sn h Kt Z := by
    simp only [wLeg_add,sum_add_distrib]
  have eS : ∑ h,(wLeg Ss h Q Z+wLeg Ss h Cm Z)=∑ h,wLeg Ss h Q Z+∑ h,wLeg Ss h Cm Z := sum_add_distrib
  rw [eP] at hP; rw [eT] at hT; rw [eS] at hS
  have hF' := (abs_le.mp hF).2
  rw [e1]
  nlinarith

end SlabHeat3D
