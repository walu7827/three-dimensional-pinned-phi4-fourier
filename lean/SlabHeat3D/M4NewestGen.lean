import SlabHeat3D.M4NewestZero

/-!
# M4: the newest descent for a general symmetric input (le:gr-identities, second line)

`newest_gen`: the statement of `newest_zero` for `Y=duh(n𝖢-s,nε𝖱W)` with any continuous
slot-symmetric `W` in place of `Z_{i,0}`. It applies to the summed tensors: `Z_{i+1}=∑_lZ_{i+1,l}`
solves `Z_{i+1}=duh(n𝖢-s,nε𝖱Z_i+b_0𝒫(Z_{i+1}-Z_{i+1,P}))` (`sum_slab_duh`), and the
insertion part splits off by linearity (`duh_add`).
-/

namespace SlabHeat3D
open Finset Function Tensor FiniteMin Matrix EulerSum
open scoped Matrix.Norms.L2Operator

namespace FiniteMin
variable {E : ℕ → Type*} [∀ i,NormedAddCommGroup (E i)] [∀ i,InnerProductSpace ℝ (E i)] [∀ i,CompleteSpace (E i)]
variable (A Pc : ∀ i,E i →L[ℝ] E i) (Rs : ∀ i,E i →L[ℝ] E (i+1)) (b0 : ℝ) {src : ℝ → E 0} (P : ℕ)

theorem sumZ_cont (hs : Continuous src) (i : ℕ) : Continuous (sumZ A Pc Rs b0 src P i) :=
  continuous_finset_sum _ fun l _ => recZ_cont A Pc Rs b0 hs i l

theorem sumZ_zero (i : ℕ) : sumZ A Pc Rs b0 src P i 0=0 := by
  simp [sumZ,recZ_zero]

/-- **The summed tensors in Duhamel form**:
`Z_{i+1}=duh(A_{i+1},R_iZ_i+b_0𝒫_{i+1}(Z_{i+1}-Z_{i+1,P}))`. -/
theorem sumZ_duh (hs : Continuous src) (i : ℕ) (r : ℝ) :
    sumZ A Pc Rs b0 src P (i+1) r=duh (A (i+1)) (fun u => Rs i (sumZ A Pc Rs b0 src P i u)+
      b0 • Pc (i+1) (sumZ A Pc Rs b0 src P (i+1) u-recZ A Pc Rs b0 src (i+1) P u)) r := by
  refine duh_unique _ ?_ (fun r => ?_) (sumZ_zero A Pc Rs b0 P (i+1)) r
  · exact ((Rs i).continuous.comp (sumZ_cont A Pc Rs b0 P hs i)).add
      (((Pc (i+1)).continuous.comp ((sumZ_cont A Pc Rs b0 P hs (i+1)).sub (recZ_cont A Pc Rs b0 hs (i+1) P))).const_smul b0)
  · have h := sumZ_deriv A Pc Rs b0 P hs (i+1) r
    rw [sumD_succ] at h
    simpa only [add_assoc] using h

end FiniteMin

section slab
variable {n M : ℕ} [NeZero M]

/-- `𝖱^*duh(n𝖢-s,nε𝖱W)(r)=nε∫_0^re^{-s(r-u)}𝖱^*e^{n(r-u)𝖢}𝖱W(u)du`. -/
theorem desc_duh (U : Matrix (Site n M) (Site n M) ℝ) (ε s : ℝ) (i : ℕ)
    (W : ℝ → Ten (SlabCoord (Site n M)) (2*i+4)) (cZ : Continuous W) (r : ℝ) :
    ContinuousLinearMap.adjoint (riseL U⁻¹ (2*i+3))
        (duh ((n:ℝ) • cSum (j:=2*i+3+3) (energyDriftMatrix U)ᵀ-s • 1)
          (fun u => ((n:ℝ)*ε) • riseL U⁻¹ (2*i+3) (W u)) r)=
      ((n:ℝ)*ε) • ∫ u in (0)..r,Real.exp (-(s*(r-u))) •
        ContinuousLinearMap.adjoint (riseL U⁻¹ (2*i+3))
          (NormedSpace.exp (((r-u)*n) • cSum (j:=2*i+3+3) (energyDriftMatrix U)ᵀ) (riseL U⁻¹ (2*i+3) (W u))) := by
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

/-- **The newest descent for a symmetric input `W`** (le:gr-identities, second line):
with `x(t)=W(r-t/n)`, `F(t)=𝖣^↓e^{t𝖢}𝖱x(t)` and `N(t)=-6𝖳(t)x(t)` (the three new legs),
`nε𝖣^↓Y(r)=b_0∫_0^{nr}e^{-st/n}(F-N)-b_0(∫_0^T6(K U^*)_{[j]})Z_{i,0}(r)+err`,
`b_0=nε^2`, `F-N` the descents containing an old leg, and
`‖err‖≤|b_0|(Te_1+3(∫_T^{nr}g)Z_s+(∫_0^Tg)(sT/n·Z_s+T/n·Z_d))`, `g=6j‖K‖`-majorant,
`e_1=6jC_0(√(2Z_sTC_d)+TC_d)` (near-invariance below the cut `T`). -/
theorem newest_gen (hn : 0<n) {U : Matrix (Site n M) (Site n M) ℝ} (hu : Uᵀ=U) (ε b0 s : ℝ) (i : ℕ)
    (W : ℝ → Ten (SlabCoord (Site n M)) (2*i+4)) (cZ : Continuous W) (sym : ∀ u,SlotSymmetric (W u).ofLp)
    {r T Zs Zd Cd C0 : ℝ} (hb0 : b0=n*ε^2) (hs : 0 ≤ s) (hT : 0 ≤ T) (hTN : T ≤ n*r)
    (g0 : ℝ → ℝ) (hg0c : Continuous g0) (hg0 : ∀ t ∈ Set.Icc 0 (n*r),‖kernel197 U t true‖ ≤ g0 t)
    (hC0 : ∀ t ∈ Set.Icc 0 T,g0 t ≤ C0)
    (hZs : ∀ u ∈ Set.Icc 0 r,‖W u‖ ≤ Zs)
    (hZd : ∀ u ∈ Set.Icc 0 r,‖W u-W r‖ ≤
      (r-u)*Zd) (hZd0 : 0 ≤ Zd)
    (hCd : ∀ u ∈ Set.Icc 0 r,‖cSum (energyDriftMatrix U)ᵀ (W u)‖ ≤ Cd) :
    let D := (energyDriftMatrix U)ᵀ
    let Y := duh ((n:ℝ) • cSum (j:=2*i+3+3) D-s • 1) (fun u => ((n:ℝ)*ε) • riseL U⁻¹ (2*i+3) (W u))
    let F := fun t => descL U⁻¹ (2*i+3) (NormedSpace.exp (t • cSum (j:=2*i+3+3) D) (riseL U⁻¹ (2*i+3) (W (r-t/n))))
    let N := fun t => -((6:ℝ) • WithLp.toLp 2 (tOp (Matrix.of fun x y => newKer U⁻¹ (flowMat D t) x y) (flowMat D t)
      (W (r-t/n)).ofLp))
    let G := fun t => (6:ℝ) • (cSum (j:=2*i+4) (returnMatrix203 U t) :
      Ten (SlabCoord (Site n M)) (2*i+4) →L[ℝ] Ten (SlabCoord (Site n M)) (2*i+4))
    let g := fun t => 6*((2*i+4:ℕ)*g0 t)
    ‖((n:ℝ)*ε) • descL U⁻¹ (2*i+3) (Y r)-b0 • (∫ t in (0)..n*r,Real.exp (-(s*t/n)) • (F t-N t))+
        b0 • (∫ t in (0)..T,G t) (W r)‖ ≤
      abs (b0)*(T*(6*((2*i+4:ℕ)*(C0*(Real.sqrt (2*Zs*(T*Cd))+T*Cd))))+3*((∫ t in T..n*r,g t)*Zs)+
        (∫ t in (0)..T,g t)*(s*T/n*Zs+T/n*Zd)) := by
  intro D Y F N G g
  have hn' : (0:ℝ)<n := Nat.cast_pos.2 hn
  have hr : 0 ≤ r := by
    by_contra h; push Not at h; nlinarith
  have mem : ∀ t ∈ Set.Icc 0 (n*r),r-t/n ∈ Set.Icc 0 r := fun t ht => by
    constructor
    · have : t/n ≤ r := by rw [div_le_iff₀ hn']; linarith [ht.2]
      linarith
    · have : 0 ≤ t/n := div_nonneg ht.1 hn'.le
      linarith
  have cS : Continuous fun t => W (r-t/n) := cZ.comp (continuous_const.sub (continuous_id.div_const _))
  have ce : Continuous fun t : ℝ => Real.exp (-(s*t/n)) :=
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
  -- the descent as a time integral
  have hdesc : ((n:ℝ)*ε) • descL U⁻¹ (2*i+3) (Y r)=
      b0 • ∫ t in (0)..n*r,Real.exp (-(s*t/n)) • F t := by
    have h0 := desc_duh U ε s i W cZ r
    have e1 : descL U⁻¹ (2*i+3) (Y r)=((n:ℝ)*ε) •
        ∫ u in (0)..r,(fun t => Real.exp (-(s*t/n)) • F t) (n*(r-u)) := by
      simp only [descL,ContinuousLinearMap.smul_apply]
      rw [h0,smul_comm,
        ← intervalIntegral.integral_smul]
      congr 1
      refine intervalIntegral.integral_congr fun u _ => ?_
      simp only [F,descL,ContinuousLinearMap.smul_apply]
      have a1 : (n:ℝ)*(r-u)/n=r-u := by field_simp
      have a2 : r-(n:ℝ)*(r-u)/n=u := by rw [a1]; ring
      rw [a2,show s*((n:ℝ)*(r-u))/n=s*(r-u) by field_simp,
        show (r-u)*(n:ℝ)=(n:ℝ)*(r-u) by ring,smul_comm]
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
    have := cSum_ret_le (j:=2*i+4) hn hu ht.1
    have := hg0 t ht
    gcongr
    exact (cSum_ret_le (j:=2*i+4) hn hu ht.1).trans (by gcongr)
  have hKn : ∀ t,‖(Matrix.of fun x y => newKer U⁻¹ (flowMat D t) x y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)‖=
      ‖kernel197 U t true‖ := fun t => by rw [kernel_true_eq]
  have hfar : ∀ t ∈ Set.Icc T (n*r),‖N t‖ ≤ g t*Zs := fun t ht => by
    have ht' : t ∈ Set.Icc 0 (n*r) := ⟨hT.trans ht.1,ht.2⟩
    simp only [N,g,norm_neg,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 6)]
    have h1 := tOp_norm_le hn hu (Matrix.of fun x y => newKer U⁻¹ (flowMat D t) x y) ht'.1 (W (r-t/n))
    rw [hKn] at h1
    have h2 := hg0 t ht'
    have h3 := hZs _ (mem t ht')
    have h4 : ‖kernel197 U t true‖*‖W (r-t/n)‖ ≤ g0 t*Zs :=
      mul_le_mul h2 h3 (norm_nonneg _) ((norm_nonneg _).trans h2)
    have h5 : (0:ℝ) ≤ (2*i+4:ℕ) := Nat.cast_nonneg _
    calc 6*‖WithLp.toLp 2 (tOp (Matrix.of fun x y => newKer U⁻¹ (flowMat D t) x y) (flowMat D t) (W (r-t/n)).ofLp)‖
        ≤ 6*((2*i+4:ℕ)*(g0 t*Zs)) := by
          gcongr; exact h1.trans (mul_le_mul_of_nonneg_left h4 h5)
      _ = 6*((2*i+4:ℕ)*g0 t)*Zs := by ring
  have hnear : ∀ t ∈ Set.Icc 0 T,‖N t+G t (W (r-t/n))‖ ≤
      6*((2*i+4:ℕ)*(C0*(Real.sqrt (2*Zs*(T*Cd))+T*Cd))) := fun t ht => by
    have ht' : t ∈ Set.Icc 0 (n*r) := ⟨ht.1,ht.2.trans hTN⟩
    set K : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ := Matrix.of fun x y => newKer U⁻¹ (flowMat D t) x y
    set x := W (r-t/n)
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
  exact newest_assemble N cN G cG (W) cZ g cg hn' hT hTN hs hRg hZs hZd hZd0 hnear hfar

end slab
end SlabHeat3D
