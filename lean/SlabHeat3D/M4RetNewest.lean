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
open Finset Function Tensor Matrix FiniteMin EulerSum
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

theorem prodOp_cont {T : ℝ → Fin j → Matrix J J ℝ} (hT : ∀ h a b,Continuous fun t => T t h a b) :
    Continuous fun t => prodOp (T t) := by
  refine continuous_clm_apply.2 fun K => ?_
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a => ?_)
  refine continuous_finset_sum _ fun b _ => ?_
  exact (continuous_finset_prod _ fun h _ => hT h (a h) (b h)).mul continuous_const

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

/-- `‖𝖳(K,SU(τ))Z‖≤j‖S‖^{j-1}‖K‖‖Z‖`. -/
theorem tOp_norm_S (hn : 0<n) {U : Matrix (Site n M) (Site n M) ℝ} (hu : Uᵀ=U) {j : ℕ}
    (K S : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) {cS : ℝ} (hcS : 0 ≤ cS) (hS : ‖S‖ ≤ cS)
    {τ : ℝ} (hτ : 0 ≤ τ) (Z : Ten (SlabCoord (Site n M)) j) :
    ‖WithLp.toLp 2 (tOp K (S*FiniteMin.flowMat (energyDriftMatrix U)ᵀ τ) Z.ofLp)‖ ≤ j*(cS^(j-1)*(‖K‖*‖Z‖)) := by
  rw [tOp_weight]
  refine (norm_sum_le _ _).trans ?_
  have : ∀ h ∈ (univ : Finset (Fin j)),‖prodOp (update (fun _ => S) h 1)
      (prodOp (update (fun _ => FiniteMin.flowMat (energyDriftMatrix U)ᵀ τ) h K) Z)‖ ≤ cS^(j-1)*(‖K‖*‖Z‖) := by
    intro h _
    refine (prodOp_update_norm S hcS hS h _).trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hcS _))
    have e3 : prodOp (update (fun _ => FiniteMin.flowMat (energyDriftMatrix U)ᵀ τ) h K) Z=
      WithLp.toLp 2 (genFlow (update (fun _ => FiniteMin.flowMat (energyDriftMatrix U)ᵀ τ) h K) Z.ofLp) := rfl
    rw [e3,genFlow_leg]
    refine (legOp_opn _ h _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (opNorm_exp_le hn hu _ hτ) (norm_nonneg _))).trans (one_mul _).le
  refine (sum_le_sum this).trans ?_
  simp

/-- `‖∑_hS_{≠h}(KU(τ)^*)_h‖≤j‖S‖^{j-1}‖K‖`. -/
theorem retS_norm {U : Matrix (Site n M) (Site n M) ℝ} (hu : Uᵀ=U) {j : ℕ}
    (K S : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) {cS : ℝ} (hcS : 0 ≤ cS) (hS : ‖S‖ ≤ cS)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    ‖(∑ h : Fin j,prodOp (update (fun _ => S) h (K*(FiniteMin.flowMat (energyDriftMatrix U)ᵀ τ)ᵀ)) :
      Ten (SlabCoord (Site n M)) j →L[ℝ] Ten (SlabCoord (Site n M)) j)‖ ≤ j*(cS^(j-1)*‖K‖) := by
  refine (norm_sum_le _ _).trans ?_
  have : ∀ h ∈ (univ : Finset (Fin j)),‖prodOp (update (fun _ => S) h (K*(FiniteMin.flowMat (energyDriftMatrix U)ᵀ τ)ᵀ))‖ ≤
      cS^(j-1)*‖K‖ := by
    intro h _
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun Z => ?_
    rw [prodOp_update_eq]
    refine (prodOp_update_norm S hcS hS h _).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hcS _)
    show ‖legOp (K*(FiniteMin.flowMat (energyDriftMatrix U)ᵀ τ)ᵀ) h Z‖ ≤ ‖K‖*‖Z‖
    rw [← legOp_mul,← legOp_adjoint,ContinuousLinearMap.comp_apply]
    refine (legOp_opn _ h _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    have h2 : ‖ContinuousLinearMap.adjoint (legOp (FiniteMin.flowMat (energyDriftMatrix U)ᵀ τ) h)‖ ≤ 1 := by
      rw [LinearIsometryEquiv.norm_map,flowMat_eq]; exact oneLeg_contract hu hτ h
    exact ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))).trans (one_mul _).le
  refine (sum_le_sum this).trans ?_
  simp

/-- `L duh(n𝖢-s,nε𝖱W)(r)=nε∫_0^re^{-s(r-u)}Le^{n(r-u)𝖢}𝖱W(u)du` for any continuous linear `L`. -/
theorem desc_duh_L {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (U : Matrix (Site n M) (Site n M) ℝ) (ε s : ℝ) (i : ℕ)
    (L : Ten (SlabCoord (Site n M)) (2*i+3+3) →L[ℝ] E)
    (W : ℝ → Ten (SlabCoord (Site n M)) (2*i+4)) (cZ : Continuous W) (r : ℝ) :
    L (duh ((n:ℝ) • cSum (j:=2*i+3+3) (energyDriftMatrix U)ᵀ-s • 1)
          (fun u => ((n:ℝ)*ε) • riseL U⁻¹ (2*i+3) (W u)) r)=
      ((n:ℝ)*ε) • ∫ u in (0)..r,Real.exp (-(s*(r-u))) •
        L (NormedSpace.exp (((r-u)*n) • cSum (j:=2*i+3+3) (energyDriftMatrix U)ᵀ) (riseL U⁻¹ (2*i+3) (W u))) := by
  set R := riseL U⁻¹ (2*i+3)
  set X : Ten (SlabCoord (Site n M)) (2*i+3+3) →L[ℝ] Ten (SlabCoord (Site n M)) (2*i+3+3) :=
    cSum (energyDriftMatrix U)ᵀ
  have cf : Continuous fun u => ((n:ℝ)*ε) • R (W u) := (R.continuous.comp cZ).const_smul _
  rw [duh_eq _ cf]
  have ce : Continuous fun u : ℝ => NormedSpace.exp ((r-u) • ((n:ℝ) • X-s • 1)) :=
    (exp_cont _).comp (continuous_const.sub continuous_id)
  rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ ((ce.clm_apply cf).intervalIntegrable 0 r),
    ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun u _ => ?_
  simp only [exp_level_split,ContinuousLinearMap.smul_apply,map_smul,smul_smul]

/-- **The weighted newest descent** (le:dir-return, second line): as `newest_gen`, for
`𝖣^↓𝒮_{j+2}Y(r)`, `𝒮=S^{⊗}`; the head kernel is `K_S(t)=newKer(U^{-1},SU(t))` (`(a_l^*SU(t)a_p)^3`)
and the completed term is `∑_hS_{≠h}(K_SU(t)^*)_h`; every bound of `newest_gen` gains `‖S‖^{j-1}`. -/
theorem newest_gen_S (hn : 0<n) {U : Matrix (Site n M) (Site n M) ℝ} (hu : Uᵀ=U) (ε b0 s : ℝ) (i : ℕ)
    (S : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) {cS : ℝ} (hcS : 0 ≤ cS) (hS : ‖S‖ ≤ cS)
    (W : ℝ → Ten (SlabCoord (Site n M)) (2*i+4)) (cZ : Continuous W) (sym : ∀ u,SlotSymmetric (W u).ofLp)
    {r T Zs Zd Cd C0 : ℝ} (hb0 : b0=n*ε^2) (hs : 0 ≤ s) (hT : 0 ≤ T) (hTN : T ≤ n*r)
    (g0 : ℝ → ℝ) (hg0c : Continuous g0)
    (hg0 : ∀ t ∈ Set.Icc 0 (n*r),‖(Matrix.of fun x y => newKer U⁻¹ (S*flowMat (energyDriftMatrix U)ᵀ t) x y :
      Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)‖ ≤ g0 t)
    (hC0 : ∀ t ∈ Set.Icc 0 T,g0 t ≤ C0)
    (hZs : ∀ u ∈ Set.Icc 0 r,‖W u‖ ≤ Zs)
    (hZd : ∀ u ∈ Set.Icc 0 r,‖W u-W r‖ ≤
      (r-u)*Zd) (hZd0 : 0 ≤ Zd)
    (hCd : ∀ u ∈ Set.Icc 0 r,‖cSum (energyDriftMatrix U)ᵀ (W u)‖ ≤ Cd) :
    let D := (energyDriftMatrix U)ᵀ
    let Y := duh ((n:ℝ) • cSum (j:=2*i+3+3) D-s • 1) (fun u => ((n:ℝ)*ε) • riseL U⁻¹ (2*i+3) (W u))
    let KS := fun t => (Matrix.of fun x y => newKer U⁻¹ (S*flowMat D t) x y :
      Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)
    let F := fun t => descL U⁻¹ (2*i+3) (prodOp (fun _ => S)
      (NormedSpace.exp (t • cSum (j:=2*i+3+3) D) (riseL U⁻¹ (2*i+3) (W (r-t/n)))))
    let N := fun t => -((6:ℝ) • WithLp.toLp 2 (tOp (KS t) (S*flowMat D t) (W (r-t/n)).ofLp))
    let G := fun t => (6:ℝ) • (∑ h : Fin (2*i+4),prodOp (update (fun _ => S) h (KS t*(flowMat D t)ᵀ)) :
      Ten (SlabCoord (Site n M)) (2*i+4) →L[ℝ] Ten (SlabCoord (Site n M)) (2*i+4))
    let g := fun t => 6*((2*i+4:ℕ)*(cS^(2*i+4-1)*g0 t))
    ‖((n:ℝ)*ε) • descL U⁻¹ (2*i+3) (prodOp (fun _ => S) (Y r))-
        b0 • (∫ t in (0)..n*r,Real.exp (-(s*t/n)) • (F t-N t))+
        b0 • (∫ t in (0)..T,G t) (W r)‖ ≤
      abs (b0)*(T*(6*((2*i+4:ℕ)*(cS^(2*i+4-1)*(C0*(Real.sqrt (2*Zs*(T*Cd))+T*Cd)))))+3*((∫ t in T..n*r,g t)*Zs)+
        (∫ t in (0)..T,g t)*(s*T/n*Zs+T/n*Zd)) := by
  intro D Y KS F N G g
  have hn' : (0:ℝ)<n := Nat.cast_pos.2 hn
  have hr : 0 ≤ r := by
    by_contra h; push Not at h; nlinarith
  have mem : ∀ t ∈ Set.Icc 0 (n*r),r-t/n ∈ Set.Icc 0 r := fun t ht => by
    constructor
    · have : t/n ≤ r := by rw [div_le_iff₀ hn']; linarith [ht.2]
      linarith
    · have : 0 ≤ t/n := div_nonneg ht.1 hn'.le
      linarith
  have cS' : Continuous fun t => W (r-t/n) := cZ.comp (continuous_const.sub (continuous_id.div_const _))
  have ce : Continuous fun t : ℝ => Real.exp (-(s*t/n)) :=
    Real.continuous_exp.comp ((continuous_const.mul continuous_id).div_const _).neg
  have cF : Continuous F :=
    ((descL U⁻¹ (2*i+3)).comp (prodOp (fun _ => S))).continuous.comp
      ((exp_cont _).clm_apply ((riseL U⁻¹ (2*i+3)).continuous.comp cS'))
  have cΦ : ∀ a b,Continuous fun t => flowMat D t a b := flowMat_cont D
  have cΦS : ∀ a b,Continuous fun t => (S*flowMat D t) a b := fun a b => by
    simp only [Matrix.mul_apply]
    exact continuous_finset_sum _ fun c _ => continuous_const.mul (cΦ c b)
  have cK : ∀ a b,Continuous fun t => KS t a b := fun a b => newKer_cont _ cΦS a b
  have cN : Continuous N := by
    refine (continuous_const.smul ?_).neg
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun t' => ?_)
    exact tOp_cont cK cΦS
      (fun s => (continuous_apply s).comp ((PiLp.continuous_ofLp 2 _).comp cS')) t'
  have cG : Continuous G := by
    refine continuous_const.smul (continuous_finset_sum _ fun h _ => prodOp_cont fun r a b => ?_)
    by_cases e : r=h
    · subst e
      simp only [update_self,Matrix.mul_apply,Matrix.transpose_apply]
      exact continuous_finset_sum _ fun c _ => (cK a c).mul (cΦ b c)
    · simp only [update_of_ne e]; exact continuous_const
  have cg : Continuous g := continuous_const.mul (continuous_const.mul (continuous_const.mul hg0c))
  -- the descent as a time integral
  have hdesc : ((n:ℝ)*ε) • descL U⁻¹ (2*i+3) (prodOp (fun _ => S) (Y r))=
      b0 • ∫ t in (0)..n*r,Real.exp (-(s*t/n)) • F t := by
    have h0 := desc_duh_L U ε s i ((descL U⁻¹ (2*i+3)).comp (prodOp (fun _ => S))) W cZ r
    have e1 : descL U⁻¹ (2*i+3) (prodOp (fun _ => S) (Y r))=((n:ℝ)*ε) •
        ∫ u in (0)..r,(fun t => Real.exp (-(s*t/n)) • F t) (n*(r-u)) := by
      have h0' : descL U⁻¹ (2*i+3) (prodOp (fun _ => S) (Y r))=_ := h0
      rw [h0']
      congr 1
      refine intervalIntegral.integral_congr fun u _ => ?_
      simp only [F,ContinuousLinearMap.comp_apply]
      have a1 : (n:ℝ)*(r-u)/n=r-u := by field_simp
      have a2 : r-(n:ℝ)*(r-u)/n=u := by rw [a1]; ring
      rw [a2,show s*((n:ℝ)*(r-u))/n=s*(r-u) by field_simp,
        show (r-u)*(n:ℝ)=(n:ℝ)*(r-u) by ring]
    have tc := newest_time_change (fun t => Real.exp (-(s*t/n)) • F t) hn' r
    rw [e1,tc,smul_smul,smul_smul,hb0]
    congr 1; field_simp
  have hsplit : b0 • (∫ t in (0)..n*r,Real.exp (-(s*t/n)) • F t)-
      b0 • (∫ t in (0)..n*r,Real.exp (-(s*t/n)) • (F t-N t))=
      b0 • ∫ t in (0)..n*r,Real.exp (-(s*t/n)) • N t := by
    rw [← smul_sub,← intervalIntegral.integral_sub ((ce.smul cF).intervalIntegrable _ _)
      ((ce.smul (cF.sub cN)).intervalIntegrable _ _)]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [smul_sub]; abel
  rw [hdesc,hsplit,← smul_add,norm_smul,Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hRg : ∀ t ∈ Set.Icc 0 (n*r),‖G t‖ ≤ g t := fun t ht => by
    simp only [G,g,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 6)]
    have h1 := retS_norm (j:=2*i+4) hu (KS t) S hcS hS ht.1
    have h2 := hg0 t ht
    gcongr
    exact h1.trans (by gcongr)
  have hfar : ∀ t ∈ Set.Icc T (n*r),‖N t‖ ≤ g t*Zs := fun t ht => by
    have ht' : t ∈ Set.Icc 0 (n*r) := ⟨hT.trans ht.1,ht.2⟩
    simp only [N,g,norm_neg,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 6)]
    have h1 := tOp_norm_S hn hu (KS t) S hcS hS ht'.1 (W (r-t/n))
    have h2 := hg0 t ht'
    have h3 := hZs _ (mem t ht')
    have h4 : ‖KS t‖*‖W (r-t/n)‖ ≤ g0 t*Zs :=
      mul_le_mul h2 h3 (norm_nonneg _) ((norm_nonneg _).trans h2)
    have h5 : (0:ℝ) ≤ (2*i+4:ℕ) := Nat.cast_nonneg _
    have h6 : (0:ℝ) ≤ cS^(2*i+4-1) := pow_nonneg hcS _
    calc 6*‖WithLp.toLp 2 (tOp (KS t) (S*flowMat D t) (W (r-t/n)).ofLp)‖
        ≤ 6*((2*i+4:ℕ)*(cS^(2*i+4-1)*(g0 t*Zs))) := by
          gcongr; exact h1.trans (by gcongr)
      _ = 6*((2*i+4:ℕ)*(cS^(2*i+4-1)*g0 t))*Zs := by ring
  have hnear : ∀ t ∈ Set.Icc 0 T,‖N t+G t (W (r-t/n))‖ ≤
      6*((2*i+4:ℕ)*(cS^(2*i+4-1)*(C0*(Real.sqrt (2*Zs*(T*Cd))+T*Cd)))) := fun t ht => by
    have ht' : t ∈ Set.Icc 0 (n*r) := ⟨ht.1,ht.2.trans hTN⟩
    set K := KS t
    set x := W (r-t/n)
    have eG : G t x=(6:ℝ) • ∑ h,prodOp (update (fun _ => S) h (K*(flowMat D t)ᵀ)) x := by
      simp only [G,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply]; rfl
    have e : N t+G t x=-((6:ℝ) • (WithLp.toLp 2 (tOp K (S*flowMat D t) x.ofLp)-
        ∑ h,prodOp (update (fun _ => S) h (K*(flowMat D t)ᵀ)) x)) := by
      rw [eG]; simp only [N,K,x,smul_sub]; abel
    rw [e,norm_neg,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 6)]
    have hKv : ∀ v : SlabCoord (Site n M) → ℝ,∑ c,(∑ s,K c s*v s)^2 ≤ ‖K‖^2*∑ c,v c^2 := fun v => by
      simpa [Matrix.mulVec,dotProduct] using sq_mulVec_opn K v
    have hn1 := tOp_near_S hn hu K S (norm_nonneg K) hcS hS hKv ht.1 x
    have hK : ‖K‖ ≤ C0 := (hg0 t ht').trans (hC0 t ht)
    have hx := hZs _ (mem t ht')
    have hc := hCd _ (mem t ht')
    have q1 : t*‖cSum D x‖ ≤ T*Cd := mul_le_mul ht.2 hc (norm_nonneg _) hT
    have q2 : 2*‖x‖*(t*‖cSum D x‖) ≤ 2*Zs*(T*Cd) :=
      mul_le_mul (by linarith) q1 (mul_nonneg ht.1 (norm_nonneg _)) (by linarith [norm_nonneg x])
    have q3 : Real.sqrt (2*‖x‖*(t*‖cSum D x‖))+t*‖cSum D x‖ ≤ Real.sqrt (2*Zs*(T*Cd))+T*Cd :=
      add_le_add (Real.sqrt_le_sqrt q2) q1
    have q4 : 0 ≤ Real.sqrt (2*‖x‖*(t*‖cSum D x‖))+t*‖cSum D x‖ :=
      add_nonneg (Real.sqrt_nonneg _) (mul_nonneg ht.1 (norm_nonneg _))
    have q5 : ‖K‖*(Real.sqrt (2*‖x‖*(t*‖cSum D x‖))+t*‖cSum D x‖) ≤ C0*(Real.sqrt (2*Zs*(T*Cd))+T*Cd) :=
      mul_le_mul hK q3 q4 ((norm_nonneg _).trans hK)
    have h5 : (0:ℝ) ≤ (2*i+4:ℕ) := Nat.cast_nonneg _
    have h6 : (0:ℝ) ≤ cS^(2*i+4-1) := pow_nonneg hcS _
    gcongr
    exact hn1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left q5 h6) h5)
  exact newest_assemble N cN G cG (W) cZ g cg hn' hT hTN hs hRg hZs hZd hZd0 hnear hfar

end slab

section ker
variable {I : Type} [Fintype I] [DecidableEq I]

/-- The reading `a_{i'}^*Φa_i` of a matrix between two physical rows. -/
def readAt (A : Matrix I I ℝ) (Φ : Matrix (SlabCoord I) (SlabCoord I) ℝ) (i' i : I) : ℝ :=
  ∑ u,∑ u',energyPositionRow A i' u*Φ u u'*energyPositionRow A i u'

theorem readAt_eq (A : Matrix I I ℝ) (Φ : Matrix (SlabCoord I) (SlabCoord I) ℝ) (i' i : I) :
    readAt A Φ i' i=energyPositionRow A i' ⬝ᵥ (Φ *ᵥ energyPositionRow A i) := by
  simp only [readAt,dotProduct,mulVec,mul_sum,mul_assoc]

theorem cube_abs_sum (v : I → ℝ) {D F : ℝ} (hd : 0 ≤ D) (h : ∀ i,|v i| ≤ D) (u : ∑ i,v i^2 ≤ F) :
    ∑ i,|v i^3| ≤ D*F := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left u hd)
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [pow_succ,abs_mul,abs_of_nonneg (sq_nonneg _),mul_comm]
  exact mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)

/-- **The kernel norm from the readings** (the proof of `kernel_norm197` for any `Φ`): if
`|a_{i'}^*Φa_i|≤D` and the squares of the readings have row and column sums `≤F`, then
`‖newKer(A,Φ)‖≤DF`. -/
theorem newKer_norm_le (A : Matrix I I ℝ) (Φ : Matrix (SlabCoord I) (SlabCoord I) ℝ) {D F : ℝ} (hd : 0 ≤ D) (hF : 0 ≤ F)
    (hD : ∀ i' i,|readAt A Φ i' i| ≤ D) (hr : ∀ i',∑ i,readAt A Φ i' i^2 ≤ F)
    (hc : ∀ i,∑ i',readAt A Φ i' i^2 ≤ F) :
    ‖(Matrix.of fun x y => newKer A Φ x y : Matrix (SlabCoord I) (SlabCoord I) ℝ)‖ ≤ D*F := by
  have ent : ∀ x y,newKer A Φ x y=Sum.elim (fun _ => 0) (fun i' => Sum.elim (fun _ => 0)
      (fun i => readAt A Φ i' i^3) y) x := fun x y => rfl
  refine op192 (mul_nonneg hd hF) ?_
  refine absolute_rows_operator _ (mul_nonneg hd hF) (fun x => ?_) (fun y => ?_)
  · rcases x with x | i'
    · simp [ent]; positivity
    · simp only [of_apply,ent,Sum.elim_inr,Fintype.sum_sum_type,Sum.elim_inl,abs_zero,sum_const_zero,zero_add]
      exact cube_abs_sum _ hd (fun i => hD i' i) (hr i')
  · rcases y with y | i
    · simp [ent]; positivity
    · simp only [of_apply,ent,Sum.elim_inr,Fintype.sum_sum_type,Sum.elim_inl,abs_zero,sum_const_zero,zero_add]
      exact cube_abs_sum (fun i' => readAt A Φ i' i) hd (fun i' => hD i' i) (hc i)

theorem mat_transpose_norm (A : Matrix I I ℝ) : ‖Aᵀ‖=‖A‖ := by
  rw [← conjTranspose_eq_transpose_of_trivial]; exact l2_opNorm_conjTranspose A

theorem posRow_sq (A : Matrix I I ℝ) (i : I) : ∑ x,energyPositionRow A i x^2 ≤ ‖A‖^2 := by
  have h := sq_mulVec_opn Aᵀ (Pi.single i 1)
  rw [mat_transpose_norm] at h
  have e1 : ∑ x,energyPositionRow A i x^2=∑ u,(Aᵀ *ᵥ Pi.single i 1) u^2 := by
    rw [Fintype.sum_sum_type]
    simp [energyPositionRow,mulVec_single_one,transpose_apply]
  have e2 : ∑ x,(Pi.single i (1:ℝ) : I → ℝ) x^2=1 := by
    rw [Finset.sum_eq_single i (fun b _ hb => by simp [Pi.single_apply,hb]) (by simp)]; simp
  rw [e1]; simpa [e2] using h

theorem posRead_sq (A : Matrix I I ℝ) (w : SlabCoord I → ℝ) :
    ∑ i,(energyPositionRow A i ⬝ᵥ w)^2 ≤ ‖A‖^2*∑ x,w x^2 := by
  have e : ∀ i,energyPositionRow A i ⬝ᵥ w=(A *ᵥ fun u => w (Sum.inl u)) i := fun i => by
    simp [dotProduct,energyPositionRow,mulVec,Fintype.sum_sum_type]
  simp_rw [e]
  refine (sq_mulVec_opn A _).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  rw [Fintype.sum_sum_type]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)

/-- **Square sums of the readings**: rows and columns of `(a_{i'}^*Ma_i)^2` sum to at most `‖A‖^4‖M‖^2`. -/
theorem readAt_sq (A : Matrix I I ℝ) (Φ : Matrix (SlabCoord I) (SlabCoord I) ℝ) :
    (∀ i',∑ i,readAt A Φ i' i^2 ≤ ‖A‖^4*‖Φ‖^2) ∧ (∀ i,∑ i',readAt A Φ i' i^2 ≤ ‖A‖^4*‖Φ‖^2) := by
  constructor
  · intro i'
    have e : ∀ i,readAt A Φ i' i=energyPositionRow A i ⬝ᵥ (Φᵀ *ᵥ energyPositionRow A i') := fun i => by
      rw [readAt_eq,dotProduct_mulVec,← mulVec_transpose,dotProduct_comm]
    simp_rw [e]
    refine (posRead_sq A _).trans ?_
    have h := sq_mulVec_opn Φᵀ (energyPositionRow A i')
    rw [mat_transpose_norm] at h
    calc ‖A‖^2*∑ x,(Φᵀ *ᵥ energyPositionRow A i') x^2 ≤ ‖A‖^2*(‖Φ‖^2*‖A‖^2) :=
          mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left (posRow_sq A i') (sq_nonneg _))) (sq_nonneg _)
      _ = ‖A‖^4*‖Φ‖^2 := by ring
  · intro i
    have e : ∀ i',readAt A Φ i' i=energyPositionRow A i' ⬝ᵥ (Φ *ᵥ energyPositionRow A i) := fun i' => readAt_eq A Φ i' i
    simp_rw [e]
    refine (posRead_sq A _).trans ?_
    have h := sq_mulVec_opn Φ (energyPositionRow A i)
    calc ‖A‖^2*∑ x,(Φ *ᵥ energyPositionRow A i) x^2 ≤ ‖A‖^2*(‖Φ‖^2*‖A‖^2) :=
          mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left (posRow_sq A i) (sq_nonneg _))) (sq_nonneg _)
      _ = ‖A‖^4*‖Φ‖^2 := by ring

end ker

section mixed
open EulerSum
variable {n M : ℕ} [NeZero M]

/-- The `ℓ¹` size of a vector in the physical columns: position rows of `B^{-1}` and momentum units. -/
def physL1 (B : Matrix (Site n M) (Site n M) ℝ) (w : SlabCoord (Site n M) → ℝ) : ℝ :=
  ∑ l,|(B *ᵥ fun u => w (Sum.inl u)) l|+∑ l,|w (Sum.inr l)|

/-- **Expansion in the physical columns**: `w=∑_l(Bw_q)_la_l+∑_lw_{p,l}e_l`. -/
theorem phys_expand (B : Matrix (Site n M) (Site n M) ℝ) (hB : Bᵀ=B) (hinv : B*B⁻¹=1) (w : SlabCoord (Site n M) → ℝ) :
    w=∑ l,(B *ᵥ fun u => w (Sum.inl u)) l • lagRow44 B false l+∑ l,w (Sum.inr l) • lagRow44 B true l := by
  funext x
  simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,lagRow44,siteReadingRow]
  rcases x with v | v
  · simp only [Bool.false_eq_true,if_false,if_true,chartEntry,mul_zero,sum_const_zero,add_zero]
    simp only [mulVec,dotProduct,sum_mul]
    rw [sum_comm]
    have : ∀ u,∑ l,B l u*w (Sum.inl u)*B⁻¹ l v=w (Sum.inl u)*(B*B⁻¹) u v := fun u => by
      rw [mul_apply,mul_sum]
      refine sum_congr rfl fun l _ => ?_
      have : B l u=B u l := by rw [← transpose_apply B u l,hB]
      rw [this]; ring
    simp_rw [this,hinv,one_apply]
    simp
  · simp only [Bool.false_eq_true,if_false,if_true,chartEntry,mul_zero,sum_const_zero,zero_add]
    simp [mul_ite]

variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)

/-- **One output `S` between physical columns keeps the integrable maximal entry** (le:gr-read,
used in the proof of le:dir-return): `|a_{i'}^*SU(t)a_i|≤‖S^*a_{i'}‖_{ℓ¹,phys}·C_{mix}(1+t)^{-14/13}`,
from co:mixed (`mixed_forward_bound`). -/
theorem readS_decay {C t : ℝ} (hc : 0<C) (ht : 0≤t)
    (decay : ∀ u ∈ Set.Icc (0:ℝ) t,positionMaximum (hartreeEnergyRoot n M hν zero_le_one hε hs)
      (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (S : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) (i' i : Site n M) :
    |readAt (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹
        (S*flowMat (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ t) i' i| ≤
      physL1 (hartreeEnergyRoot n M hν zero_le_one hε hs)
        (Sᵀ *ᵥ energyPositionRow (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ i')*(mixedCost44 ν C*markDecay t) := by
  set U := hartreeEnergyRoot n M hν zero_le_one hε hs
  set D := (energyDriftMatrix U)ᵀ
  set w := Sᵀ *ᵥ energyPositionRow U⁻¹ i'
  have hU : Uᵀ=U := energy_root_symm hν hε hs
  have hinv : U*U⁻¹=1 :=
    mul_nonsing_inv _ ((U).isUnit_iff_isUnit_det.mp (physical_energy_root_posDef hν zero_le_one hε hs).isUnit)
  have e1 : readAt U⁻¹ (S*flowMat D t) i' i=w ⬝ᵥ oneCoefficientFlow U t (lagRow44 U false i) := by
    have f : oneCoefficientFlow U t (lagRow44 U false i)=flowMat D t *ᵥ energyPositionRow U⁻¹ i := by
      rw [lagRow44,position_site_row,flowMat_eq,← oneLeg_mulVec]; rfl
    rw [f,readAt_eq,← mulVec_mulVec,dotProduct_mulVec]
    simp only [w]
    rw [mulVec_transpose]
  rw [e1]
  conv_lhs => rw [phys_expand U hU hinv w,add_dotProduct,sum_dotProduct,sum_dotProduct]
  simp only [smul_dotProduct,smul_eq_mul]
  have hb : ∀ c (l : Site n M),|lagRow44 U c l ⬝ᵥ oneCoefficientFlow U t (lagRow44 U false i)| ≤
      mixedCost44 ν C*markDecay t := fun c l => mixed_forward_bound hν hε hs hc ht decay c false l i
  have hK : 0 ≤ mixedCost44 ν C*markDecay t := (abs_nonneg _).trans (hb false i)
  refine (abs_add_le _ _).trans ?_
  unfold physL1
  rw [add_mul,sum_mul,sum_mul]
  refine add_le_add ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => ?_))
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => ?_))
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hb false l) (abs_nonneg _)
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hb true l) (abs_nonneg _)

/-- **The weighted head kernel is integrable** (the `g_0` of `newest_gen_S`):
`‖newKer(U^{-1},SU(t))‖≤L C_{mix}(1+t)^{-14/13}‖U^{-1}‖^4c_S^2` when `‖S^*a_{i'}‖_{ℓ¹,phys}≤L`. -/
theorem newKer_S_bound {C t : ℝ} (hc : 0<C) (ht : 0≤t)
    (decay : ∀ u ∈ Set.Icc (0:ℝ) t,positionMaximum (hartreeEnergyRoot n M hν zero_le_one hε hs)
      (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (S : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) {cS L : ℝ} (hcS : 0 ≤ cS) (hS : ‖S‖ ≤ cS)
    (hL : ∀ i',physL1 (hartreeEnergyRoot n M hν zero_le_one hε hs)
      (Sᵀ *ᵥ energyPositionRow (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ i') ≤ L) :
    ‖(Matrix.of fun x y => newKer (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹
        (S*flowMat (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ t) x y :
      Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)‖ ≤
      (L*(mixedCost44 ν C*markDecay t))*(‖(hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹‖^4*cS^2) := by
  set U := hartreeEnergyRoot n M hν zero_le_one hε hs
  set Φ := S*flowMat (energyDriftMatrix U)ᵀ t
  have hU : Uᵀ=U := energy_root_symm hν hε hs
  have hK : 0 ≤ mixedCost44 ν C*markDecay t :=
    mul_nonneg (mixed_cost_pos hc).le (mark_decay_pos ht).le
  have hΦ : ‖Φ‖ ≤ cS := by
    refine (l2_opNorm_mul _ _).trans ?_
    have := oneLeg_norm hU ht
    rw [flowMat_eq]
    calc ‖S‖*‖oneLegMat U t‖ ≤ cS*1 := mul_le_mul hS this (norm_nonneg _) hcS
      _ = cS := mul_one _
  have hD : ∀ i' i,|readAt U⁻¹ Φ i' i| ≤ L*(mixedCost44 ν C*markDecay t) := fun i' i =>
    (readS_decay hν hε hs hc ht decay S i' i).trans (mul_le_mul_of_nonneg_right (hL i') hK)
  have hL0 : 0 ≤ L := by
    obtain ⟨i⟩ : Nonempty (Site n M) := inferInstance
    exact (sum_nonneg fun _ _ => abs_nonneg _).trans ((le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _)).trans (hL i))
  have hF : ‖U⁻¹‖^4*‖Φ‖^2 ≤ ‖U⁻¹‖^4*cS^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hΦ 2) (by positivity)
  obtain ⟨hr,hcol⟩ := readAt_sq U⁻¹ Φ
  exact newKer_norm_le U⁻¹ Φ (mul_nonneg hL0 hK) (by positivity) hD (fun i' => (hr i').trans hF) (fun i => (hcol i).trans hF)

end mixed

end SlabHeat3D
