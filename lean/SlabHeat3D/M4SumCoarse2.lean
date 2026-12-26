import SlabHeat3D.M4SumCoarse
import SlabHeat3D.M4RiseWork

/-!
# M4: le:gr-sum on the slab with the descent cut at `U_*`

le:gr-identities completes the descent kernel "from `U_*` to `n` at cost `U_*^{-c}`", while the
insertion multiplier `\mathcal P_j` is cut at `T_*` (`T_*<U_*`). The tail `∫_{T_*}^{U_*}` of the
return acts on the summed tensor `\hat Z_i` and is relative: `⟨\hat Z,6(∫_T^{T_d}KU^*)_{[j]}\hat Z⟩
\le6j(∫_T^{T_d}‖K‖)‖\hat Z‖^2\le(6K_t/c_0)⟨\hat Z,Λ_{[j]}\hat Z⟩` (`ret_tail_le`, with `lam_lower`).
So `gr_sum_slab_coarse2` takes the descent input `e_{i,l}` with the cut `T_d` and adds `6K_t/c_0`
to the relative error. With `T_d=U_*` the descent error is a negative power of size, as needed for
the penalty chain of pr:dir-energy ("The tensors must be summed before this bound is applied").
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor Set EulerSum
open scoped BigOperators Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]

/-- **The return tail beyond the multiplier cut is relative.** -/
theorem ret_tail_le (hn : 0<n) {U : Matrix (Site n M) (Site n M) ℝ} (hu : Uᵀ=U) {T Td Kt : ℝ} (hT : 0 ≤ T)
    (hTd : T ≤ Td) (hKt : (∫ t in T..Td,‖kernel197 U t true‖) ≤ Kt) {j : ℕ} (W : Ten (SlabCoord (Site n M)) j) :
    inner ℝ W (cSum (j:=j) ((6:ℝ) • ∫ t in Icc (0:ℝ) Td,returnMatrix203 U t) W) ≤
      inner ℝ W (cSum (j:=j) ((6:ℝ) • ∫ t in Icc (0:ℝ) T,returnMatrix203 U t) W)+6*j*Kt*‖W‖^2 := by
  have hRc := return_cont203 U
  have hTd0 : 0 ≤ Td := hT.trans hTd
  rw [← cSum_integral hRc Td hTd0 W,← cSum_integral hRc T hT W]
  set F : ℝ → (Ten (SlabCoord (Site n M)) j →L[ℝ] Ten (SlabCoord (Site n M)) j) :=
    fun t => (6:ℝ) • (cSum (j:=j) (returnMatrix203 U t) : Ten (SlabCoord (Site n M)) j →L[ℝ] Ten (SlabCoord (Site n M)) j)
  have hFc : Continuous F := continuous_const.smul (cSum_cont hRc)
  have hsplit : (∫ t in (0)..Td,F t)=(∫ t in (0)..T,F t)+∫ t in T..Td,F t :=
    (intervalIntegral.integral_add_adjacent_intervals (hFc.intervalIntegrable _ _) (hFc.intervalIntegrable _ _)).symm
  rw [hsplit,ContinuousLinearMap.add_apply,inner_add_right]
  have hKc : Continuous fun t => ‖kernel197 U t true‖ := continuous_norm.comp (continuous_matrix (kernel_cont203 U))
  have hFn : ‖∫ t in T..Td,F t‖ ≤ 6*j*Kt := by
    refine (intervalIntegral.norm_integral_le_integral_norm hTd).trans ?_
    have hmono : (∫ t in T..Td,‖F t‖) ≤ ∫ t in T..Td,6*j*‖kernel197 U t true‖ := by
      refine intervalIntegral.integral_mono_on hTd (hFc.norm.intervalIntegrable _ _)
        ((continuous_const.mul hKc).intervalIntegrable _ _) fun t ht => ?_
      simp only [F]
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 6)]
      have := cSum_ret_le hn hu (hT.trans ht.1) (j:=j)
      nlinarith
    refine hmono.trans ?_
    rw [intervalIntegral.integral_const_mul]
    have : (0:ℝ) ≤ 6*j := by positivity
    exact mul_le_mul_of_nonneg_left hKt this
  have hin : inner ℝ W ((∫ t in T..Td,F t) W) ≤ 6*j*Kt*‖W‖^2 := by
    refine (real_inner_le_norm _ _).trans ?_
    have h1 := (ContinuousLinearMap.le_opNorm (∫ t in T..Td,F t) W).trans
      (mul_le_mul_of_nonneg_right hFn (norm_nonneg W))
    have := mul_le_mul_of_nonneg_left h1 (norm_nonneg W)
    nlinarith
  linarith

/-- **le:gr-sum on the slab with two cuts**: the descent completed to `T_d` (`U_*` in
le:gr-identities), the insertion multiplier cut at `T` (`T_*`). -/
theorem gr_sum_slab_coarse2 {ν : ℝ} (hν : 0<ν) :
    ∃ K c Q κ τ₀ Q' Ds cl0 : ℝ,0 ≤ Ds ∧ 0<cl0 ∧ ∀ (n M : ℕ) [NeZero M] {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<ν^4),0<n →
    ∀ (dd : SlabCoord (Site n M)) (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type} [Fintype ι] (a τ : ι → ℝ)
    (z : ι → ℤ × ℤ) {τmax : ℝ},0 ≤ H → 0 ≤ τmax → (∀ ν',0 ≤ H+τ ν') → (∀ ν',τ ν' ≤ τmax) →
    ∀ (χ : ℝ → ℝ),Continuous χ → ∀ (G : Ten (SlabCoord (Site n M)) 2),SlotSymmetric G.ofLp → ∀ (P m : ℕ)
    {C Lχ Cχ Tst B T Td Kt : ℝ},b0=n*ε^2 → (∀ i,0 ≤ sc i) → 0<C → 0 ≤ T → T ≤ Td →
    (∫ t in T..Td,‖EulerSum.kernel197 (hartreeEnergyRoot n M hν zero_le_one hε hs) t true‖) ≤ Kt →
    (Ds*(1+T)^(-(1:ℝ)/6)+6*Kt/cl0)<1 → (∀ i ≤ m,1/2 ≤ ((1-(Ds*(1+T)^(-(1:ℝ)/6)+6*Kt/cl0))/(1+(Ds*(1+T)^(-(1:ℝ)/6)+6*Kt/cl0)))^i) →
    n*B+(P:ℝ)*(H+τmax) ≤ Tst →
    (∀ u ∈ Icc (0:ℝ) Tst,positionMaximum (hartreeEnergyRoot n M hν zero_le_one hε hs)
      (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ u≤C*(1+u)^(-((7:ℝ)/6))) →
    0 ≤ Lχ → (∀ r ∈ Icc 0 B,∀ u ∈ Icc 0 r,|χ u-χ r| ≤ Lχ*(r-u)) → (∀ u ∈ Icc 0 B,|χ u| ≤ Cχ) →
    ∀ (η : ℝ → ℝ),Continuous η → (∀ r,0 ≤ η r) →
    ∀ (e : ℕ → ℕ → ℝ → ℝ) {N : ℕ},2*N<n+1 → 2*N<M → ∀ (R : ℕ) {δl : ℝ},0<δl →
    (∀ (s : Bool) (k : SlabWave),‖dT ν T k s-∑ i,(a i:ℂ)*Complex.exp (Complex.I*(τ i*(waveSign s*om ν k)))*
        (fourier (z i).1 k.2.1*fourier (z i).2 k.2.2)‖ ≤ T^(-2:ℝ)) →
    (∃ ρ : ι ≃ ι,∀ i,a (ρ i)=a i ∧ τ (ρ i)=τ i ∧ z (ρ i)=(-(z i).1,(z i).2)) →
    (∃ ρ : ι ≃ ι,∀ i,a (ρ i)=a i ∧ τ (ρ i)=τ i ∧ z (ρ i)=((z i).1,-(z i).2)) →
    ∀ {Bd : ℝ},(∀ k s,‖dT ν T k s‖ ≤ Bd) → (∀ i,|τ i| ≤ H) →
    ∀ (Fs : ℕ → ℝ),
    (∀ r ∈ Icc 0 B,∀ i ≤ m,‖scSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ 1) G) P i r‖+
      Real.sqrt n*‖cSum (j:=2*i+4) (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ
        (scSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ 1) G) P i r)‖ ≤ Fs i) →
    (∀ r ∈ Icc 0 B,∀ i < m,∀ l ∈ range (P+1),
      ‖((n:ℝ)*ε) • descL (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ (2*i+3)
          (recSlab (hartreeEnergyRoot n M hν zero_le_one hε hs) (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ ε b0 H sc a τ z χ
            ((((n:ℝ)*ε) • riseL (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ 1) G) (i+1) l r)+
        b0 • (∫ t in (0)..Td,((6:ℝ) • (cSum (j:=2*i+4) (EulerSum.returnMatrix203 (hartreeEnergyRoot n M hν zero_le_one hε hs) t) :
          Ten (SlabCoord (Site n M)) (2*i+4) →L[ℝ] Ten (SlabCoord (Site n M)) (2*i+4))))
          (recSlab (hartreeEnergyRoot n M hν zero_le_one hε hs) (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ ε b0 H sc a τ z χ
            ((((n:ℝ)*ε) • riseL (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ 1) G) i l r)‖ ≤ e i l r) →
    (∀ r ∈ Icc 0 B,∀ i < m,b0*locErr ν ε K c Q T R N (2*i+4) n δl (Fs i)+
      facW i*(‖scSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ 1) G) P i r‖*
      ∑ l ∈ range (P+1),e i l r) ≤ η r) →
    (∀ i ≤ m,∀ r ∈ Icc 0 B,b0*(Fs i*shiftErr ν ε κ τ₀ Q' T H Bd (∑ i,|a i|) R (2*i+4) n δl (Fs i)) ≤ η r) →
    (∀ r ∈ Icc 0 B,abs (χ r)*srcSmall ν C G b0 r Lχ Cχ P (∑ ν',|a ν'|) ≤ η r) →
    (∀ r ∈ Icc 0 B,∀ i ≤ m,
      |b0*inner ℝ (scSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ 1) G) P i r)
        (grP (hartreeEnergyRoot n M hν zero_le_one hε hs) H a τ z (2*i+4)
          (scRec hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ 1) G) i P r))| ≤ η r) →
    0 ≤ B →
    (    ∀ r ∈ Icc 0 B,∑ i ∈ range (m+1),
      (‖scSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ 1) G) P i r‖^2+
        2*sc i*∫ u in (0)..r,‖scSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ 1) G) P i u‖^2) ≤
      4*((2*‖G‖*(abs b0*srcK ν C G*13))*(∫ u in (0)..r,χ u^2)+(m+1)*∫ u in (0)..r,3*η u)) ∧
    ∀ i,1 ≤ i → i ≤ m → sc i*(∫ u in (0)..B,‖scSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ 1) G) P i u‖^2)+
      (1-((Ds*(1+T)^(-(1:ℝ)/6)+6*Kt/cl0)))*(∫ u in (0)..B,b0*inner ℝ (scSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ 1) G) P i u) (cSum (j:=2*i+4) (LamM (n:=n) (M:=M) ν) (scSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ 1) G) P i u))) ≤
      (1+((Ds*(1+T)^(-(1:ℝ)/6)+6*Kt/cl0)))*(∫ u in (0)..B,b0*inner ℝ (scSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ 1) G) P (i-1) u) (cSum (j:=2*(i-1)+4) (LamM (n:=n) (M:=M) ν) (scSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ 1) G) P (i-1) u)))+
        ∫ u in (0)..B,3*η u := by
  obtain ⟨K,c,Q,D,cl,hK,hc,hQ,hD,hcl,hL⟩ := loc_coarse hν
  obtain ⟨κ,τ₀,Q',D',cl',hκ,hτ₀,hQ',hD',hcl',hI⟩ := ins_coarse2 hν
  obtain ⟨cl0,hcl0,hlam⟩ := lam_lower hν
  refine ⟨K,c,Q,κ,τ₀,Q',max (D/cl) (D'/cl'),cl0,le_max_of_le_left (div_nonneg hD hcl.le),hcl0,?_⟩
  intro n M _ ε hε hs hn dd b0 H sc ι _ a τ z τmax hH hτmax hτ hτ' χ hχ G hG P m C Lχ Cχ Tst B T Td Kt hb0 hsc hC hT
    hTd hKt hδ1 hw hTst decay hLχ hLip hCχ η hηc hη0 e N hN hM R δl hδl happ hr1 hr2 Bd hBd hτH Fs hFs hE hηr hηi hηs
    hlast hB
  have hb : 0 ≤ b0 := by rw [hb0]; positivity
  have hT6 : 0 ≤ (1+T)^(-(1:ℝ)/6) := Real.rpow_nonneg (by linarith) _
  have hLam : ∀ {j : ℕ} (Z : Ten (SlabCoord (Site n M)) j),0 ≤ inner ℝ Z (cSum (LamM (n:=n) (M:=M) ν) Z) := by
    intro j Z
    exact (by positivity : (0:ℝ) ≤ cl0*j*‖Z‖^2).trans (hlam n M Z)
  have hKt0 : 0 ≤ Kt := (intervalIntegral.integral_nonneg hTd fun _ _ => norm_nonneg _).trans hKt
  have hδt : 0 ≤ 6*Kt/cl0 := by positivity
  have m1 : D*(1+T)^(-(1:ℝ)/6)/cl ≤ max (D/cl) (D'/cl')*(1+T)^(-(1:ℝ)/6) := by
    rw [div_eq_mul_inv,mul_right_comm,← div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hT6
  have m2 : D'*(1+T)^(-(1:ℝ)/6)/cl' ≤ max (D/cl) (D'/cl')*(1+T)^(-(1:ℝ)/6) := by
    rw [div_eq_mul_inv,mul_right_comm,← div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hT6
  have hu := forward_root_symmetric hν zero_le_one hε hs (n:=n) (M:=M)
  refine gr_sum_slab hν hε hs hn dd b0 H sc a τ z hH hτmax hτ hτ' χ hχ G hG P m hb0 hsc hC (hT.trans hTd)
    (add_nonneg (mul_nonneg (le_max_of_le_left (div_nonneg hD hcl.le)) hT6) hδt) hδ1 hw hTst decay hLχ hLip hCχ η hηc
    hη0 e (fun i r => locErr ν ε K c Q T R N (2*i+4) n δl (Fs i))
    (fun i r => b0*(Fs i*shiftErr ν ε κ τ₀ Q' T H Bd (∑ i,|a i|) R (2*i+4) n δl (Fs i))) hE ?_ ?_ hηr
    (fun r hr i hi => hηi i hi r hr) hηs hlast hB
  · intro r hr i hi
    set W := scSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ 1) G) P i r
    have h := hL n M hε hs hn hT hN hM R hδl _ (hFs r hr i hi.le)
    have hl := hLam W
    have h2 := mul_le_mul_of_nonneg_right (show 1+D*(1+T)^(-(1:ℝ)/6)/cl ≤ 1+max (D/cl) (D'/cl')*(1+T)^(-(1:ℝ)/6) by linarith) hl
    have ht := ret_tail_le hn hu hT hTd hKt W
    have hlw := hlam n M W
    have hj : (0:ℝ) < ((2*i+4:ℕ):ℝ) := by positivity
    have h3 : 6*((2*i+4:ℕ):ℝ)*Kt*‖W‖^2 ≤ 6*Kt/cl0*inner ℝ W (cSum (LamM (n:=n) (M:=M) ν) W) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hcl0]
      have := mul_le_mul_of_nonneg_left hlw (by positivity : (0:ℝ) ≤ 6*Kt)
      nlinarith
    dsimp only
    linarith
  · intro r hr i hi
    have h := hI n M hε hs hn hT a τ z happ hr1 hr2 hBd hH hτH R (2*i+4) hδl hb _ (hFs r hr i hi)
    have hl := mul_nonneg hb (hLam (scSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ 1) G) P i r))
    have : -(1-D'*(1+T)^(-(1:ℝ)/6)/cl') ≤ -(1-(max (D/cl) (D'/cl')*(1+T)^(-(1:ℝ)/6)+6*Kt/cl0)) := by linarith
    have h2 := mul_le_mul_of_nonneg_right this hl
    dsimp only
    linarith

end

end SlabHeat3D
