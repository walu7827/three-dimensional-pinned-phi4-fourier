import SlabHeat3D.M4RecScale

/-!
# M4: the newest descent of the first insertion level (le:gr-identities, second line)

Inputs for the concrete newest term: continuity in time of the newest integrand
(`flowMat_cont`, `newKer_cont`, `tOp_cont`), the return integrand `6·(K(t)U(t)^*)_{[j]}` as a
continuous operator family (`cSum_cont`), and the bounds `‖𝖳(t)x‖≤j‖K(t)‖‖x‖`
(`tOp_norm_le`), `‖(K(t)U(t)^*)_{[j]}‖≤j‖K(t)‖` (`cSum_ret_le`), with `K(t)` the kernel of
le:decay (`kernel_true_eq`).
-/

namespace SlabHeat3D
open Finset Function Tensor FiniteMin Matrix EulerSum
open scoped Matrix.Norms.L2Operator

theorem flowMat_cont {σ : Type*} [Fintype σ] [DecidableEq σ] (A : Matrix σ σ ℝ) (a b : σ) :
    Continuous fun t => flowMat A t a b := by
  unfold flowMat mflow
  simp only [Matrix.of_apply]
  exact (continuous_apply a).comp ((exp_cont _).clm_apply continuous_const)

section
variable {I : Type*} [Fintype I]
local notation "J" => SlabCoord I

theorem newKer_cont (A : Matrix I I ℝ) {Φ : ℝ → Matrix J J ℝ} (hΦ : ∀ a b,Continuous fun t => Φ t a b) (x y : J) :
    Continuous fun t => newKer A (Φ t) x y := by
  rcases x with x|i' <;> rcases y with y|i <;> simp only [newKer,Sum.elim_inl,Sum.elim_inr] <;>
    first | exact continuous_const | fun_prop

theorem tOp_cont {m : ℕ} {K Φ : ℝ → Matrix J J ℝ} (hK : ∀ a b,Continuous fun t => K t a b)
    (hΦ : ∀ a b,Continuous fun t => Φ t a b) {X : ℝ → SlotArray J m} (hX : ∀ s,Continuous fun t => X t s)
    (t' : Fin m → J) : Continuous fun t => tOp (K t) (Φ t) (X t) t' := by
  unfold tOp genFlow
  refine continuous_finset_sum _ fun h _ => continuous_finset_sum _ fun s _ => ?_
  refine (continuous_finset_prod _ fun k _ => ?_).mul (hX s)
  by_cases e : k=h
  · subst e; simp only [update_self]; exact hK _ _
  · simp only [update_of_ne e]; exact hΦ _ _
end

section
variable {J : Type*} [Fintype J] [DecidableEq J] {j : ℕ}

/-- `X ↦ X_{[j]}` as a linear map into operators. -/
noncomputable def cSumLin : Matrix J J ℝ →ₗ[ℝ] (Ten J j →L[ℝ] Ten J j) where
  toFun X := cSum X
  map_add' X Y := by simp only [cSum,legOp_add,sum_add_distrib]
  map_smul' c X := by simp only [cSum,legOp_smul,smul_sum,RingHom.id_apply]

theorem cSum_cont {X : ℝ → Matrix J J ℝ} (hX : Continuous X) : Continuous fun t => cSum (j:=j) (X t) :=
  (LinearMap.continuous_of_finiteDimensional (cSumLin (J:=J) (j:=j))).comp hX

theorem cSum_norm_le (X : Matrix J J ℝ) {c : ℝ} (hc : 0 ≤ c) (h : ∀ l : Fin j,‖legOp X l‖ ≤ c) :
    ‖cSum (j:=j) X‖ ≤ j*c := by
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum fun l _ => h l).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
end

section slab
variable {n M : ℕ} [NeZero M]

theorem kernel_true_eq (U : Matrix (Site n M) (Site n M) ℝ) (t : ℝ) :
    kernel197 U t true=Matrix.of fun x y => newKer U⁻¹ (flowMat (energyDriftMatrix U)ᵀ t) x y := by
  rw [kernel_eq205,EulerSum.kernel205_true,newKer_eq,flowMat_eq]; rfl

theorem ret_kernel (U : Matrix (Site n M) (Site n M) ℝ) (t : ℝ) :
    returnMatrix203 U t=kernel197 U t true*(flowMat (energyDriftMatrix U)ᵀ t)ᵀ := by
  rw [kernel_true_eq,newRet_eq]

/-- `‖(K(t)U(t)^*)_{[j]}‖≤j‖K(t)‖`. -/
theorem cSum_ret_le (hn : 0<n) {U : Matrix (Site n M) (Site n M) ℝ} (hu : Uᵀ=U) {t : ℝ} (ht : 0 ≤ t) {j : ℕ} :
    ‖(cSum (j:=j) (returnMatrix203 U t) : Ten (SlabCoord (Site n M)) j →L[ℝ] Ten (SlabCoord (Site n M)) j)‖ ≤ j*‖kernel197 U t true‖ := by
  refine cSum_norm_le _ (norm_nonneg _) fun l => ?_
  rw [ret_kernel,← legOp_mul,← legOp_adjoint]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have h1 : ‖legOp (kernel197 U t true) l‖ ≤ ‖kernel197 U t true‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun W => legOp_opn _ l W
  have h2 : ‖ContinuousLinearMap.adjoint (legOp (flowMat (energyDriftMatrix U)ᵀ t) l)‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map,flowMat_eq]; exact oneLeg_contract hu ht l
  calc _ ≤ ‖kernel197 U t true‖*1 := mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)
    _ = _ := mul_one _

/-- `‖𝖳(t)x‖≤j‖K‖‖x‖`. -/
theorem tOp_norm_le (hn : 0<n) {U : Matrix (Site n M) (Site n M) ℝ} (hu : Uᵀ=U) {j : ℕ}
    (K : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (Z : Ten (SlabCoord (Site n M)) j) :
    ‖WithLp.toLp 2 (tOp K (flowMat (energyDriftMatrix U)ᵀ τ) Z.ofLp)‖ ≤ j*(‖K‖*‖Z‖) := by
  have e : WithLp.toLp 2 (tOp K (flowMat (energyDriftMatrix U)ᵀ τ) Z.ofLp)=
      ∑ h,WithLp.toLp 2 (genFlow (update (fun _ => flowMat (energyDriftMatrix U)ᵀ τ) h K) Z.ofLp) := by
    apply WithLp.ofLp_injective; funext t; simp [tOp]
  rw [e]
  refine (norm_sum_le _ _).trans ?_
  have : ∀ h ∈ (univ : Finset (Fin j)),‖WithLp.toLp 2 (genFlow (update (fun _ => flowMat (energyDriftMatrix U)ᵀ τ) h K)
      Z.ofLp)‖ ≤ ‖K‖*‖Z‖ := by
    intro h _
    rw [genFlow_leg]
    refine (legOp_opn _ h _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (opNorm_exp_le hn hu _ hτ) (norm_nonneg _))).trans (one_mul _).le
  refine (sum_le_sum this).trans ?_
  simp
/-- **The newest descent of the first insertion level** (le:gr-identities, second line, `l=0`):
with `x(t)=Z_{i,0}(r-t/n)`, `F(t)=𝖣^↓e^{t𝖢}𝖱x(t)` and `N(t)=-6𝖳(t)x(t)` (the three new legs),
`nε𝖣^↓Z_{i+1,0}(r)=b_0∫_0^{nr}e^{-st/n}(F-N)-b_0(∫_0^T6(K U^*)_{[j]})Z_{i,0}(r)+err`,
`b_0=nε^2`, `F-N` the descents containing an old leg, and
`‖err‖≤|b_0|(Te_1+3(∫_T^{nr}g)Z_s+(∫_0^Tg)(sT/n·Z_s+T/n·Z_d))`, `g=6j‖K‖`-majorant,
`e_1=6jC_0(√(2Z_sTC_d)+TC_d)` (near-invariance below the cut `T`). -/
theorem newest_zero (hn : 0<n) {U : Matrix (Site n M) (Site n M) ℝ} (hu : Uᵀ=U) (ε b0 H : ℝ) (sc : ℕ → ℝ)
    {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ) {χ : ℝ → ℝ} (hχ : Continuous χ)
    (S0 : Ten (SlabCoord (Site n M)) 4) (hS : ∀ p,permL p S0=S0) (i : ℕ) {r T Zs Zd Cd C0 : ℝ}
    (hb0 : b0=n*ε^2) (hs : 0 ≤ sc (i+1)) (hT : 0 ≤ T) (hTN : T ≤ n*r)
    (g0 : ℝ → ℝ) (hg0c : Continuous g0) (hg0 : ∀ t ∈ Set.Icc 0 (n*r),‖kernel197 U t true‖ ≤ g0 t)
    (hC0 : ∀ t ∈ Set.Icc 0 T,g0 t ≤ C0)
    (hZs : ∀ u ∈ Set.Icc 0 r,‖recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i 0 u‖ ≤ Zs)
    (hZd : ∀ u ∈ Set.Icc 0 r,‖recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i 0 u-recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i 0 r‖ ≤
      (r-u)*Zd) (hZd0 : 0 ≤ Zd)
    (hCd : ∀ u ∈ Set.Icc 0 r,‖cSum (energyDriftMatrix U)ᵀ (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i 0 u)‖ ≤ Cd) :
    let Z := recSlab U U⁻¹ ε b0 H sc a τ z χ S0
    let D := (energyDriftMatrix U)ᵀ
    let F := fun t => descL U⁻¹ (2*i+3) (NormedSpace.exp (t • cSum (j:=2*i+3+3) D) (riseL U⁻¹ (2*i+3) (Z i 0 (r-t/n))))
    let N := fun t => -((6:ℝ) • WithLp.toLp 2 (tOp (Matrix.of fun x y => newKer U⁻¹ (flowMat D t) x y) (flowMat D t)
      (Z i 0 (r-t/n)).ofLp))
    let G := fun t => (6:ℝ) • (cSum (j:=2*i+4) (returnMatrix203 U t) :
      Ten (SlabCoord (Site n M)) (2*i+4) →L[ℝ] Ten (SlabCoord (Site n M)) (2*i+4))
    let g := fun t => 6*((2*i+4:ℕ)*g0 t)
    ‖((n:ℝ)*ε) • descL U⁻¹ (2*i+3) (Z (i+1) 0 r)-b0 • (∫ t in (0)..n*r,Real.exp (-(sc (i+1)*t/n)) • (F t-N t))+
        b0 • (∫ t in (0)..T,G t) (Z i 0 r)‖ ≤
      abs (b0)*(T*(6*((2*i+4:ℕ)*(C0*(Real.sqrt (2*Zs*(T*Cd))+T*Cd))))+3*((∫ t in T..n*r,g t)*Zs)+
        (∫ t in (0)..T,g t)*(sc (i+1)*T/n*Zs+T/n*Zd)) := by
  intro Z D F N G g
  have hn' : (0:ℝ)<n := Nat.cast_pos.2 hn
  have hr : 0 ≤ r := by
    by_contra h; push Not at h; nlinarith
  have mem : ∀ t ∈ Set.Icc 0 (n*r),r-t/n ∈ Set.Icc 0 r := fun t ht => by
    constructor
    · have : t/n ≤ r := by rw [div_le_iff₀ hn']; linarith [ht.2]
      linarith
    · have : 0 ≤ t/n := div_nonneg ht.1 hn'.le
      linarith
  have cZ : Continuous (Z i 0) := rec_slab_cont U U⁻¹ ε b0 H sc a τ z S0 hχ i 0
  have cS : Continuous fun t => Z i 0 (r-t/n) := cZ.comp (continuous_const.sub (continuous_id.div_const _))
  have ce : Continuous fun t : ℝ => Real.exp (-(sc (i+1)*t/n)) :=
    Real.continuous_exp.comp ((continuous_const.mul continuous_id).div_const _).neg
  have cF : Continuous F :=
    (descL U⁻¹ (2*i+3)).continuous.comp ((exp_cont _).clm_apply ((riseL U⁻¹ (2*i+3)).continuous.comp cS))
  have cΦ : ∀ a b,Continuous fun t => flowMat D t a b := flowMat_cont D
  have cN : Continuous N := by
    refine (continuous_const.smul ?_).neg
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun t' => ?_)
    exact tOp_cont (fun a b => newKer_cont _ cΦ a b) cΦ
      (fun s => (continuous_apply s).comp ((PiLp.continuous_ofLp 2 _).comp cS)) t'
  have cG : Continuous G := continuous_const.smul (cSum_cont (return_cont203 U))
  have cg : Continuous g := continuous_const.mul (continuous_const.mul hg0c)
  have sym : ∀ u,SlotSymmetric (Z i 0 u).ofLp := fun u p t => by
    have := congrArg (fun X : Ten (SlabCoord (Site n M)) (2*i+4) => X.ofLp t)
      (rec_slab_symm U U⁻¹ ε b0 H sc a τ z hχ S0 hS i 0 u p)
    simpa using this
  -- the descent as a time integral
  have hdesc : ((n:ℝ)*ε) • descL U⁻¹ (2*i+3) (Z (i+1) 0 r)=
      b0 • ∫ t in (0)..n*r,Real.exp (-(sc (i+1)*t/n)) • F t := by
    have h0 := rec_slab_descent_zero U U⁻¹ ε b0 H sc a τ z hχ S0 i r
    have e1 : descL U⁻¹ (2*i+3) (Z (i+1) 0 r)=((n:ℝ)*ε) •
        ∫ u in (0)..r,(fun t => Real.exp (-(sc (i+1)*t/n)) • F t) (n*(r-u)) := by
      simp only [descL,ContinuousLinearMap.smul_apply]
      rw [show (ContinuousLinearMap.adjoint (riseL U⁻¹ (2*i+3))) (Z (i+1) 0 r)=_ from h0,smul_comm,
        ← intervalIntegral.integral_smul]
      congr 1
      refine intervalIntegral.integral_congr fun u _ => ?_
      simp only [F,descL,ContinuousLinearMap.smul_apply]
      have a1 : (n:ℝ)*(r-u)/n=r-u := by field_simp
      have a2 : r-(n:ℝ)*(r-u)/n=u := by rw [a1]; ring
      rw [a2,show sc (i+1)*((n:ℝ)*(r-u))/n=sc (i+1)*(r-u) by field_simp,
        show (r-u)*(n:ℝ)=(n:ℝ)*(r-u) by ring,smul_comm]
    have tc := newest_time_change (fun t => Real.exp (-(sc (i+1)*t/n)) • F t) hn' r
    rw [e1,tc,smul_smul,smul_smul,hb0]
    congr 1; field_simp
  have hsplit : b0 • (∫ t in (0)..n*r,Real.exp (-(sc (i+1)*t/n)) • F t)-
      b0 • (∫ t in (0)..n*r,Real.exp (-(sc (i+1)*t/n)) • (F t-N t))=
      b0 • ∫ t in (0)..n*r,Real.exp (-(sc (i+1)*t/n)) • N t := by
    rw [← smul_sub,← intervalIntegral.integral_sub ((ce.smul cF).intervalIntegrable _ _)
      ((ce.smul (cF.sub cN)).intervalIntegrable _ _)]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [smul_sub]; abel
  rw [hdesc,hsplit,← smul_add,norm_smul,Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hRg : ∀ t ∈ Set.Icc 0 (n*r),‖G t‖ ≤ g t := fun t ht => by
    simp only [G,g,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 6)]
    have := cSum_ret_le (j:=2*i+4) hn hu ht.1
    have := hg0 t ht
    gcongr
    exact (cSum_ret_le (j:=2*i+4) hn hu ht.1).trans (by gcongr)
  have hKn : ∀ t,‖(Matrix.of fun x y => newKer U⁻¹ (flowMat D t) x y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)‖=
      ‖kernel197 U t true‖ := fun t => by rw [kernel_true_eq]
  have hfar : ∀ t ∈ Set.Icc T (n*r),‖N t‖ ≤ g t*Zs := fun t ht => by
    have ht' : t ∈ Set.Icc 0 (n*r) := ⟨hT.trans ht.1,ht.2⟩
    simp only [N,g,norm_neg,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 6)]
    have h1 := tOp_norm_le hn hu (Matrix.of fun x y => newKer U⁻¹ (flowMat D t) x y) ht'.1 (Z i 0 (r-t/n))
    rw [hKn] at h1
    have h2 := hg0 t ht'
    have h3 := hZs _ (mem t ht')
    have h4 : ‖kernel197 U t true‖*‖Z i 0 (r-t/n)‖ ≤ g0 t*Zs :=
      mul_le_mul h2 h3 (norm_nonneg _) ((norm_nonneg _).trans h2)
    have h5 : (0:ℝ) ≤ (2*i+4:ℕ) := Nat.cast_nonneg _
    calc 6*‖WithLp.toLp 2 (tOp (Matrix.of fun x y => newKer U⁻¹ (flowMat D t) x y) (flowMat D t) (Z i 0 (r-t/n)).ofLp)‖
        ≤ 6*((2*i+4:ℕ)*(g0 t*Zs)) := by
          gcongr; exact h1.trans (mul_le_mul_of_nonneg_left h4 h5)
      _ = 6*((2*i+4:ℕ)*g0 t)*Zs := by ring
  have hnear : ∀ t ∈ Set.Icc 0 T,‖N t+G t (Z i 0 (r-t/n))‖ ≤
      6*((2*i+4:ℕ)*(C0*(Real.sqrt (2*Zs*(T*Cd))+T*Cd))) := fun t ht => by
    have ht' : t ∈ Set.Icc 0 (n*r) := ⟨ht.1,ht.2.trans hTN⟩
    set K : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ := Matrix.of fun x y => newKer U⁻¹ (flowMat D t) x y
    set x := Z i 0 (r-t/n)
    have eR : K*(flowMat D t)ᵀ=returnMatrix203 U t := newRet_eq U t
    have eG : G t x=(6:ℝ) • ∑ h,legOp (K*(flowMat D t)ᵀ) h x := by
      rw [eR]; simp only [G,ContinuousLinearMap.smul_apply,cSum,ContinuousLinearMap.sum_apply]
    have e : N t+G t x=-((6:ℝ) • (WithLp.toLp 2 (tOp K (flowMat D t) x.ofLp)-∑ h,legOp (K*(flowMat D t)ᵀ) h x)) := by
      rw [eG]; simp only [N,K,x,smul_sub]; abel
    rw [e,norm_neg,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 6)]
    have hn1 := tOp_near hn hu K (norm_nonneg K) (EulerSum.array192 le_rfl) ht.1 x
    have hK : ‖K‖ ≤ C0 := by rw [hKn]; exact (hg0 t ht').trans (hC0 t ht)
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
    gcongr
    exact hn1.trans (mul_le_mul_of_nonneg_left q5 h5)
  exact newest_assemble N cN G cG (Z i 0) cZ g cg hn' hT hTN hs hRg hZs hZd hZd0 hnear hfar

end slab

end SlabHeat3D
