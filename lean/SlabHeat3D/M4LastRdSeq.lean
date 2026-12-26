import SlabHeat3D.M4LastInsSlab
import SlabHeat3D.M4TestEnergy3
import SlabHeat3D.M4EnergySeq
import SlabHeat3D.M4GradeTotal
import SlabHeat3D.M4GradeSmall
import SlabHeat3D.M4ReadGrade
import SlabHeat3D.M4LastInsK8
import SlabHeat3D.M4EnergyErr
import SlabHeat3D.M4GrEtaSeq
import SlabHeat3D.M4WeightLocU
import SlabHeat3D.M4TrialSlab
import SlabHeat3D.M4TestFun

/-!
# M4: the last insertion of a middle grade, read on the test, along the sequence

Read-back item 2, the input `B_2` of `grade_trial`: the last (uncancelled) insertion
`|φ(𝒫Z_{i,P})|` (technical.tex: the last uncancelled insertion costs `2^{-P}`). `last_rd_Y`: on one
slab `w_i‖Z_{i,P}‖\le2^{-P}\sqrt Y` (`slab_coarse_Y` with the inputs of `last_ins_slab`).
`last_rd_slab`: with the insertion bound of `ins_coarse` (`p_i=j(B_d+T^{-2})`, `q_i=`testRho, as in
`test_energy3`), `b_0w_i|φ(𝒫Z_{i,P})|\le c_φ(η_0+b_0p_i2^{-P}+b_0w_iq_i)`, where `η_0` bounds the
`lastInsB` of `test_energy3`. `last_rd_seq`: along the sequence, multiplied by `(2i+4)!`, below an
exponentially small sequence times `‖Λ^{-1}x‖`, for every level `i\le m_{\rm test}` (the top
level included). The sequence pieces: `last_k8` (the errors `\sum_{i\le m}((\mathrm{last})_++b_0p_i2^{-P}
+b_0w_iq_i)` are `K8Small`: `k8Small_lastInsB`, `k8Small_polyExp_Pstar`, `negl_rhoB`), `last_rd_seq0`
(the setup of `energy_seq` with `last_rd_slab` in place of `test_energy3`, any functional `φ`), and
the conversion `(2i+4)!=w_i^2`, `w_i|h|\le\sqrt2N` (`test_coef_le`), `N\le e^{c(m+2)}‖Λ^{-1}x‖`
(`grV_le_lamI`), the factor `e^{c(m+2)}` being absorbed by `K8Small.mul_exp`.
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor EulerSum Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

section slab
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs
local notation "D" => energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs)

include hν hε hs in
set_option maxHeartbeats 4000000 in
/-- **The size of the last window of the test on one slab**: `w_i‖Z_{i,P}‖\le2^{-P}\sqrt Y`. -/
theorem last_rd_Y (hn : 0<n) (dd : J) (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ)
    (z : ι → ℤ × ℤ) {χ χ' : ℝ → ℝ} (hχd : ∀ r,HasDerivAt χ (χ' r) r) (hχ' : Continuous χ') (hχ0 : χ 0=0)
    (G : Ten J 2) (hG : SlotSymmetric G.ofLp) (i P : ℕ)
    {C1 N1 Tst1 C B pg p q Xχ Xχ' Lχ Tst Rd Cl κ μ μs κR Kr0 : ℝ}
    (hb0 : b0=n*ε^2) (hH : 0 ≤ H) (hτH : ∀ i,|τ i| ≤ H) (hsc : ∀ i,0 ≤ sc i) (hc1 : 0<C1) (hN1 : 0 ≤ N1)
    (hc : 0<C) (hB : 0 ≤ B) (hpg : 0 ≤ pg) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hPg : ∀ i' ≤ i,∀ v,‖grP U H a τ z (2*i'+4) v‖ ≤ pg*‖v‖)
    (hX : ∀ u ∈ Icc 0 B,|χ u| ≤ Xχ) (hX' : ∀ u ∈ Icc 0 B,|χ' u| ≤ Xχ') (hL : 0 ≤ Lχ)
    (hLip : ∀ r ∈ Icc 0 B,∀ u ∈ Icc 0 r,|χ u-χ r| ≤ Lχ*(r-u))
    (hTst : ((i:ℝ)+2*P+3)*(n*B+2*H) ≤ Tst)
    (decay : ∀ u ∈ Icc (0:ℝ) Tst,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (hTst1 : N1 ≤ Tst1) (decay1 : ∀ u ∈ Icc (0:ℝ) Tst1,positionMaximum U U⁻¹ u≤C1*(1+u)^(-((7:ℝ)/6)))
    (hUB : Ustar n ≤ n*B) (hU1 : Ustar n ≤ Tst1) (hRd : 0<Rd) (hCl : 0 ≤ Cl) (hμ : 0<μ) (hκ : 0 ≤ κ)
    (hloc : ∀ t,0 ≤ t → ∀ (q : Bool) (l i : I),|energyPositionRow (U)⁻¹ l ⬝ᵥ mflow (D) t (siteReadingRow (U)⁻¹ q i)| ≤
      Cl*Real.exp (t*κ)*Real.exp (-(μ*slabDistance l i)))
    (hμs : 0<μs) (hκR : 0 ≤ κR)
    (hΨ : CLoc (fromBlocks (U)⁻¹ 0 0 0) μs κR) (hΦ : CLoc (fromBlocks (U)ᵀ 0 0 1) μs κR)
    (hKr0 : 0 ≤ Kr0) (hKr : ∀ i' ≤ i,riseK n ν ε C B i' ≤ Kr0)
    (hPq : ∀ r ∈ Icc 0 B,∀ i' ≤ i,∀ l ≤ P,
      ‖grP U H a τ z (2*i'+4) (recSlab U U⁻¹ ε b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL U⁻¹ 1) G) i' l r)‖ ≤
        p*‖recSlab U U⁻¹ ε b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL U⁻¹ 1) G) i' l r‖+q) :
    ∀ r ∈ Icc 0 B,‖facW i • recSlab U U⁻¹ ε b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL U⁻¹ 1) G) i P r‖ ≤
      (2:ℝ)^(-(P:ℤ))*Real.sqrt (lastInsA b0
        (lastSrcC n b0 ‖G‖ (wS 1 (κR*1*κR) μs 1) (srcK ν C1 G) (srcK ν C G) Lχ Xχ B N1)
        (∑ i' ∈ range i,∑ l ∈ range (P+1),descTestB ν n i' l ε b0 B C pg Xχ Xχ' ‖(((n:ℝ)*ε) • riseL U⁻¹ 1) G‖
          ‖G‖ (∑ ν',|a ν'|) 1 (κR*1*κR) μs Rd Cl κ μ (2*((κR*1*κR)*(2*(1+1/μs))^3)) (mixedCost44 ν C) (1/ν)
          ‖(U)⁻¹‖ 0 Kr0 sc) q i P/
        lastInsRate b0 (6*((2*i+4:ℕ):ℝ)*(∫ s in (0)..Ustar n,kerG (2*((κR*1*κR)*(2*(1+1/μs))^3)) (mixedCost44 ν C1) ‖(U)⁻¹‖ 1 s)) p*
        (Real.exp (lastInsRate b0 (6*((2*i+4:ℕ):ℝ)*(∫ s in (0)..Ustar n,kerG (2*((κR*1*κR)*(2*(1+1/μs))^3)) (mixedCost44 ν C1) ‖(U)⁻¹‖ 1 s)) p*B)-1)) := by
  set S0 := (((n:ℝ)*ε) • riseL U⁻¹ 1) G with hS0d
  have hnr : (0:ℝ)<n := by exact_mod_cast hn
  have hb00 : 0 ≤ b0 := by rw [hb0]; positivity
  have hχc : Continuous χ := continuous_iff_continuousAt.2 fun r => (hχd r).continuousAt
  have hU : (U)ᵀ=U := energy_root_symm hν hε hs
  have hXχ : 0 ≤ Xχ := (abs_nonneg _).trans (hX 0 ⟨le_rfl,hB⟩)
  set Lk := 2*((κR*1*κR)*(2*(1+1/μs))^3) with hLkd
  set mc := mixedCost44 ν C with hmcd
  have hUi : ‖(U)⁻¹‖ ≤ 1/ν := hinv_norm hν hε hs
  have hmc : 0 ≤ mc := (mixed_cost_pos hc).le
  have hLk : 0 ≤ Lk := by simp only [Lk]; positivity
  have hnB : (n:ℝ)*B ≤ Tst := by
    have : (0:ℝ) ≤ ((i:ℝ)+2*P+2)*(n*B+2*H) := by positivity
    nlinarith
  -- the weight one is local
  have hS1 : ∀ i0 q0 l0,|physCoef U ((1 : Matrix J J ℝ)ᵀ *ᵥ energyPositionRow (U)⁻¹ i0) q0 l0| ≤
      (κR*1*κR)*Real.exp (-(μs*slabDistance i0 l0)) :=
    fun i0 q0 l0 => phys_loc U hμs.le hΨ (cloc_one μs) hΦ hκR zero_le_one hκR i0 q0 l0
  have hker : ∀ t ∈ Icc (0:ℝ) (n*B),‖(Matrix.of fun x y => newKer U⁻¹ (1*flowMat (D)ᵀ t) x y : Matrix J J ℝ)‖ ≤
      kerG Lk mc ‖(U)⁻¹‖ 1 t := fun t ht =>
    ker_decay_S hν hε hs hc decay zero_le_one mat_norm_one_le (by positivity) hμs hS1 ht.1 (ht.2.trans hnB)
  set mc1 := mixedCost44 ν C1 with hmc1d
  have hmc1 : 0 ≤ mc1 := (mixed_cost_pos hc1).le
  have hker1 : ∀ t ∈ Icc (0:ℝ) (Ustar n),‖(Matrix.of fun x y => newKer U⁻¹ (1*flowMat (D)ᵀ t) x y : Matrix J J ℝ)‖ ≤
      kerG Lk mc1 ‖(U)⁻¹‖ 1 t := fun t ht =>
    ker_decay_S hν hε hs hc1 decay1 zero_le_one mat_norm_one_le (by positivity) hμs hS1 ht.1 (ht.2.trans hU1)
  -- the plain return generator
  set γ := 6*((2*i+4:ℕ):ℝ)*(∫ s in (0)..Ustar n,kerG Lk mc1 ‖(U)⁻¹‖ 1 s) with hγd
  have hU0 : 0 ≤ Ustar n := by unfold Ustar; positivity
  have hγ0 : 0 ≤ γ := by
    have : 0 ≤ ∫ s in (0)..Ustar n,kerG Lk mc1 ‖(U)⁻¹‖ 1 s :=
      intervalIntegral.integral_nonneg hU0 fun s _ => by unfold kerG; positivity
    positivity
  have hG1 : ∀ i' ≤ i,∀ v : Ten J (2*i'+4),‖(∫ s in (0)..Ustar n,retG 1 (D)ᵀ U i' s) v‖ ≤ γ*‖v‖ := by
    intro i' hi' v
    have h := retG_one_int (D)ᵀ U i' hU0 ((kerG_cont Lk mc1 ‖(U)⁻¹‖ 1).intervalIntegrable _ _) (fun s hs => by
      have hf : ‖flowMat (D)ᵀ s‖ ≤ 1 := by rw [flowMat_eq]; exact oneLeg_norm hU hs.1
      have hft : ‖(flowMat (D)ᵀ s)ᵀ‖ ≤ 1 := by rw [norm_transpose_real]; exact hf
      refine (norm_mul_le _ _).trans ?_
      have hk := hker1 s ⟨hs.1,hs.2⟩
      have : 0 ≤ ‖(Matrix.of fun x y => newKer U⁻¹ (1*flowMat (D)ᵀ s) x y : Matrix J J ℝ)‖ := norm_nonneg _
      nlinarith [norm_nonneg ((flowMat (D)ᵀ s)ᵀ)]) v
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have hI : 0 ≤ ∫ s in (0)..Ustar n,kerG Lk mc1 ‖(U)⁻¹‖ 1 s :=
      intervalIntegral.integral_nonneg hU0 fun s _ => by unfold kerG; positivity
    have : ((2*i'+4:ℕ):ℝ) ≤ ((2*i+4:ℕ):ℝ) := by exact_mod_cast (by omega : 2*i'+4 ≤ 2*i+4)
    simp only [γ]; gcongr
  -- the plain descent
  set Ed := ∑ i' ∈ range i,∑ l ∈ range (P+1),descTestB ν n i' l ε b0 B C pg Xχ Xχ' ‖S0‖
    ‖G‖ (∑ ν',|a ν'|) 1 (κR*1*κR) μs Rd Cl κ μ Lk mc (1/ν) ‖(U)⁻¹‖ 0 Kr0 sc with hEdd
  have hdesc := desc_test_pt hν hε hs hn dd b0 H sc a τ z hχd hχ' hχ0 G hG i P (σ:=1) (mc:=mc) (a0:=1/ν)
    (Ss:=1) (Sl:=1) (κS:=1) (δ:=0) (Lk:=Lk) hb0 hH hτH hsc hc hB hpg hPg hX hX' hTst decay hUB hRd hCl hμ hκ hloc
    zero_le_one mat_norm_one_le mat_norm_one_le hμs hκR zero_le_one hΨ hΦ (cloc_one μs) hLk hmc (fun t ht => (hker t ht).trans (kerG_mono_a hLk hmc (norm_nonneg ((U)⁻¹)) hUi t))
    (by simp) hKr0 hKr
  have hdterm : ∀ i' < i,∀ l ≤ P,∀ r ∈ Icc 0 B,
      ‖((n:ℝ)*ε) • descL U⁻¹ (2*i'+3) (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 (i'+1) l r)+
        b0 • (∫ s in (0)..Ustar n,retG 1 (D)ᵀ U i' s) (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i' l r)‖ ≤ Ed := by
    intro i' hi' l hl r hr
    have h := hdesc i' hi' l hl r hr
    rw [prodOp_ones] at h
    refine h.trans ?_
    have hnn : ∀ i0 ∈ range i,∀ l0 ∈ range (P+1),0 ≤ descTestB ν n i0 l0 ε b0 B C pg Xχ Xχ' ‖S0‖
        ‖G‖ (∑ ν',|a ν'|) 1 (κR*1*κR) μs Rd Cl κ μ Lk mc (1/ν) ‖(U)⁻¹‖ 0 Kr0 sc := fun i0 hi0 l0 hl0 =>
      (norm_nonneg _).trans (by
        have := hdesc i0 (mem_range.1 hi0) l0 (Nat.lt_succ_iff.1 (mem_range.1 hl0)) 0 ⟨le_rfl,hB⟩
        rw [prodOp_ones] at this; exact this)
    have h1 := single_le_sum (f:=fun l0 => descTestB ν n i' l0 ε b0 B C pg Xχ Xχ' ‖S0‖
        ‖G‖ (∑ ν',|a ν'|) 1 (κR*1*κR) μs Rd Cl κ μ Lk mc (1/ν) ‖(U)⁻¹‖ 0 Kr0 sc)
      (fun l0 hl0 => hnn i' (mem_range.2 hi') l0 hl0) (mem_range.2 (Nat.lt_succ_of_le hl))
    have h2 := single_le_sum (f:=fun i0 => ∑ l0 ∈ range (P+1),descTestB ν n i0 l0 ε b0 B C pg Xχ Xχ' ‖S0‖
        ‖G‖ (∑ ν',|a ν'|) 1 (κR*1*κR) μs Rd Cl κ μ Lk mc (1/ν) ‖(U)⁻¹‖ 0 Kr0 sc)
      (fun i0 hi0 => sum_nonneg fun l0 hl0 => hnn i0 hi0 l0 hl0) (mem_range.2 hi')
    exact h1.trans h2
  -- the source work
  set w := wS 1 (κR*1*κR) μs 1
  set K1 := srcK ν C1 G
  set K := srcK ν C G
  set c1 := lastSrcC n b0 ‖G‖ w K1 K Lχ Xχ B N1 with hc1d
  have hw0 : 0 ≤ w := by simp only [w]; unfold wS; have := le_max_left 1 (1:ℝ); positivity
  have hK0 : 0 ≤ K := by simp only [K]; unfold srcK; positivity
  have hK10 : 0 ≤ K1 := by simp only [K1]; unfold srcK; have := (mixed_cost_pos (ν:=ν) hc1).le; positivity
  have hsrc : ∀ r ∈ Icc 0 B,inner ℝ (scRec hν hε hs b0 H sc a τ z χ S0 0 0 r) (facW 0 • (χ r • S0)) ≤ c1 := by
    intro r hr
    have hχr := hX r hr
    have h := src_work_S2 hν hε hs hn dd b0 H sc a τ z (τmax:=H) hH hH (fun ν' => by linarith [(abs_le.1 (hτH ν')).1])
      (fun ν' => (le_abs_self _).trans (hτH ν')) χ hχc G hG 0 (C1:=C1) (C:=C) (N1:=N1) (r:=r) (Lχ:=Lχ) (Cχ:=Xχ)
      (Tst1:=Tst1) (Tst:=Tst) hb0 (hsc 0) hc1 hc hN1 hr.1 hTst1
      (by have : (n:ℝ)*r ≤ n*B := mul_le_mul_of_nonneg_left hr.2 hnr.le
          simp only [Nat.cast_zero,zero_mul,add_zero]; linarith) decay1 decay hL (hLip r hr)
      (fun u hu => hX u ⟨hu.1,hu.2.trans hr.2⟩) mat_norm_one_le (by positivity) hμs hS1
    have e : scRec hν hε hs b0 H sc a τ z χ S0 0 0 r=prodOp (fun _ => (1 : Matrix J J ℝ))
        (facW 0 • slabSum hν hε hs b0 H sc a τ z χ S0 0 0 r) := by
      rw [prodOp_ones]; simp [scRec,slabSum]
    rw [e]
    refine h.trans ?_
    simp only [Finset.range_zero,sum_empty,mul_zero,add_zero]
    have hR1 := src_rem_le (n:=n) (b0:=b0) (G:=‖G‖) (w:=w) (K:=K1) (L:=Lχ) (Cχ:=Xχ) (B:=B) (Sg:=0) (r:=r)
      (χr:=χ r) hb00 (norm_nonneg _) hw0 hK10 hL le_rfl hr.1 hr.2 hχr
    have hd := (EulerSum.delay193_pos hN1).le
    have hGn := norm_nonneg G
    have hχa := abs_nonneg (χ r)
    have t1 : 2*abs (χ r)*‖G‖*(abs b0*(w*K1)*(13/12*(1+n*r)^((12:ℝ)/13))*(Lχ/n)) ≤
        srcRemB n b0 ‖G‖ w K1 Lχ Xχ B 0 := by
      refine le_trans (le_of_eq ?_) hR1; ring
    have t2 : 2*abs (χ r)*‖G‖*(abs b0*(w*K)*(13*(abs (χ r)+Lχ/n*(n*r))*EulerSum.delay193 N1)) ≤
        2*Xχ*‖G‖*(abs b0*(w*K)*(13*(Xχ+Lχ*B)*EulerSum.delay193 N1)) := by
      have e : Lχ/n*(n*r)=Lχ*r := by field_simp
      rw [e]
      have h1 : abs (χ r)+Lχ*r ≤ Xχ+Lχ*B := add_le_add hχr (mul_le_mul_of_nonneg_left hr.2 hL)
      have h0 : 0 ≤ abs (χ r)+Lχ*r := add_nonneg hχa (mul_nonneg hL hr.1)
      have hk : 0 ≤ abs b0*(w*K) := mul_nonneg (abs_nonneg _) (mul_nonneg hw0 hK0)
      have q1 : 13*(abs (χ r)+Lχ*r)*EulerSum.delay193 N1 ≤ 13*(Xχ+Lχ*B)*EulerSum.delay193 N1 := by gcongr
      have q2 := mul_le_mul_of_nonneg_left q1 hk
      have q3 : 0 ≤ abs b0*(w*K)*(13*(abs (χ r)+Lχ*r)*EulerSum.delay193 N1) :=
        mul_nonneg hk (mul_nonneg (mul_nonneg (by norm_num) h0) hd)
      have q4 : 2*abs (χ r)*‖G‖ ≤ 2*Xχ*‖G‖ := mul_le_mul_of_nonneg_right (by linarith) hGn
      exact mul_le_mul q4 q2 q3 (by positivity)
    have t0 : 2*‖G‖*(abs b0*(w*K1)*13)*χ r^2 ≤ 2*‖G‖*(abs b0*(w*K1)*13)*Xχ^2 := by
      have hk : 0 ≤ 2*‖G‖*(abs b0*(w*K1)*13) := by positivity
      have : χ r^2 ≤ Xχ^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ hχa hχr 2
      exact mul_le_mul_of_nonneg_left this hk
    simp only [c1,lastSrcC,srcTailB]
    linarith
  have hc10 : 0 ≤ c1 := by
    have := hsrc 0 ⟨le_rfl,hB⟩
    have e : inner ℝ (scRec hν hε hs b0 H sc a τ z χ S0 0 0 0) (facW 0 • (χ 0 • S0))=0 := by
      rw [hχ0,zero_smul,smul_zero,inner_zero_right]
    linarith
  have hE : ∀ r ∈ Icc 0 B,∀ i' < i,∀ l ≤ P,∃ G' : Ten J (2*i'+4) →L[ℝ] Ten J (2*i'+4),(∀ v,‖G' v‖ ≤ γ*‖v‖) ∧
      ‖((n:ℝ)*ε) • descL U⁻¹ (2*i'+3) (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 (i'+1) l r)+
        b0 • G' (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i' l r)‖ ≤ Ed := fun r hr i' hi' l hl =>
    ⟨∫ s in (0)..Ustar n,retG 1 (D)ᵀ U i' s,hG1 i' hi'.le,hdterm i' hi' l hl r hr⟩
  have hY := (slab_coarse_Y hν hε hs hn b0 H sc a τ z χ hχc S0 i P (B:=B) (c1:=c1) (γ:=γ) (E:=Ed) (p:=p) (q:=q)
    hb00 hsc hγ0 hp hq hc10 hsrc hE (fun r hr i' hi' l hl => hPq r hr i' hi' l hl.le)).1
  intro r hr
  have hb' : 0 < lastInsRate b0 γ p := by unfold lastInsRate; positivity
  have ha' : 0 ≤ lastInsA b0 c1 Ed q i P := by unfold lastInsA; positivity
  have hmono : lastInsA b0 c1 Ed q i P/lastInsRate b0 γ p*(Real.exp (lastInsRate b0 γ p*r)-1) ≤
      lastInsA b0 c1 Ed q i P/lastInsRate b0 γ p*(Real.exp (lastInsRate b0 γ p*B)-1) := by
    have : Real.exp (lastInsRate b0 γ p*r) ≤ Real.exp (lastInsRate b0 γ p*B) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hr.2 hb'.le)
    have : 0 ≤ lastInsA b0 c1 Ed q i P/lastInsRate b0 γ p := div_nonneg ha' hb'.le
    nlinarith
  have hYi : ∑ l ∈ range (P+1),(4:ℝ)^l*‖facW i • recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l r‖^2 ≤
      lastInsA b0 c1 Ed q i P/lastInsRate b0 γ p*(Real.exp (lastInsRate b0 γ p*B)-1) := by
    refine le_trans ?_ ((hY r hr).trans hmono)
    have := single_le_sum (f:=fun i' => ∑ l ∈ range (P+1),(4:ℝ)^l*‖scRec hν hε hs b0 H sc a τ z χ S0 i' l r‖^2)
      (fun i' _ => sum_nonneg fun l _ => by positivity) (mem_range.2 (Nat.lt_succ_self i))
    simpa only [scRec] using this
  exact pow2_norm_le (X:=fun l => ‖facW i • recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l r‖) (fun l => norm_nonneg _) hYi le_rfl

include hν hε hs in
set_option maxHeartbeats 8000000 in
/-- **The last insertion read on the test, on one slab.** -/
theorem last_rd_slab (hn : 0<n) (dd : J) (H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ)
    (z : ι → ℤ × ℤ) {χ χ' : ℝ → ℝ} (hχd : ∀ r,HasDerivAt χ (χ' r) r) (hχ' : Continuous χ') (hχ0 : χ 0=0)
    (G : Ten J 2) (hG : SlotSymmetric G.ofLp) (m P : ℕ)
    {b0 C1 N1 Tst1 C B p Xχ Xχ' Lχ Tst Rd Cl κ μ μs κR Kr0 F η0 S0b Tw Bd' Qi κi τi Ac : ℝ}
    (hb0 : b0=n*ε^2) (hH : 0 ≤ H) (hτH : ∀ i,|τ i| ≤ H) (hsc : ∀ i,0 ≤ sc i) (hc1 : 0<C1) (hN1 : 0 ≤ N1) (hc : 0<C) (hp : 0 ≤ p)
    (hP : ∀ i ≤ m,∀ v,‖grP U H a τ z (2*i+4) v‖ ≤ p*‖v‖) (hB : 0 ≤ B)
    (hX : ∀ u ∈ Icc 0 B,|χ u| ≤ Xχ) (hX' : ∀ u ∈ Icc 0 B,|χ' u| ≤ Xχ') (hL : 0 ≤ Lχ)
    (hLip : ∀ r ∈ Icc 0 B,∀ u ∈ Icc 0 r,|χ u-χ r| ≤ Lχ*(r-u))
    (hTst : ((m:ℝ)+2*P+3)*(n*B+2*H) ≤ Tst)
    (decay : ∀ u ∈ Icc (0:ℝ) Tst,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (hTst1 : N1 ≤ Tst1) (decay1 : ∀ u ∈ Icc (0:ℝ) Tst1,positionMaximum U U⁻¹ u≤C1*(1+u)^(-((7:ℝ)/6)))
    (hUB : Ustar n ≤ n*B) (hU1 : Ustar n ≤ Tst1) (hRd : 0<Rd) (hCl : 0 ≤ Cl) (hμ : 0<μ) (hκ : 0 ≤ κ)
    (hloc : ∀ t,0 ≤ t → ∀ (q : Bool) (l i : I),|energyPositionRow (U)⁻¹ l ⬝ᵥ mflow (D) t (siteReadingRow (U)⁻¹ q i)| ≤
      Cl*Real.exp (t*κ)*Real.exp (-(μ*slabDistance l i)))
    (hμs : 0<μs) (hκR : 0 ≤ κR)
    (hΨ : CLoc (fromBlocks (U)⁻¹ 0 0 0) μs κR) (hΦ : CLoc (fromBlocks (U)ᵀ 0 0 1) μs κR) (hKr0 : 0 ≤ Kr0)
    (hKr : ∀ i' ≤ m,riseK n ν ε C B i' ≤ Kr0)
    (hS0b : ‖(((n:ℝ)*ε) • riseL U⁻¹ 1) G‖ ≤ S0b)
    (hF : ∀ i ≤ m,facW i*∑ l ∈ range (P+1),recF n ν ε (coarseB (riseK n ν ε C B) (b0*p*B) (x00 n ν ε C B Xχ ‖G‖))
        (coarseB (riseK n ν ε C B) (b0*p*B) (x00 n ν ε C B Xχ' ‖G‖)) sc b0 p Xχ S0b i l ≤ F)
    (hBd' : 0 ≤ Bd') (hQi : 0 ≤ Qi) (hκi : 0 ≤ κi) (hτi : 0<τi) (hTw : 0 ≤ Tw) (hAc : 0 ≤ Ac)
    (hins : ∀ (R' j : ℕ) {δ : ℝ},0<δ → ∀ (Z : Ten J j) {F' : ℝ},‖Z‖+Real.sqrt n*‖cSum (D)ᵀ Z‖ ≤ F' →
      ‖grP U H a τ z j Z‖ ≤ j*Bd'*‖Z‖+(j*(∑ i,|a i|)*(j*((rootShiftC ν ε+Qi*Real.exp (2*H*κi)*Real.exp (-τi*R'))*(2*H)*‖Z‖+
          2*(2*R'+2)*layerB ν ε n δ j F'))+
          (j*(Bd'+Tw^(-2:ℝ))*H*‖cSum (perGen ν n M) Z‖+j*Tw^(-2:ℝ)*‖Z‖)))
    (hcper : ∀ {j : ℕ} (Z : Ten J j) {F' δ : ℝ},0<δ → ‖Z‖+Real.sqrt n*‖cSum (D)ᵀ Z‖ ≤ F' →
      ‖cSum (perGen ν n M) Z‖ ≤ F'/Real.sqrt n+j*rootShiftC ν ε*F'+j*(Ac*layerB ν ε n δ j F')+
        Real.sqrt j*Real.sqrt (F'*(F'/Real.sqrt n)))
    (hη4 : ∀ i ≤ m,lastInsB b0 2 (lastSrcC n b0 ‖G‖ (wS 1 (κR*1*κR) μs 1) (srcK ν C1 G) (srcK ν C G) Lχ Xχ B N1)
        (6*((2*i+4:ℕ):ℝ)*(∫ s in (0)..Ustar n,kerG (2*((κR*1*κR)*(2*(1+1/μs))^3)) (mixedCost44 ν C1) ‖(U)⁻¹‖ 1 s))
        (∑ i' ∈ range i,∑ l ∈ range (P+1),descTestB ν n i' l ε b0 B C p Xχ Xχ' S0b
          ‖G‖ (∑ ν',|a ν'|) 1 (κR*1*κR) μs Rd Cl κ μ (2*((κR*1*κR)*(2*(1+1/μs))^3)) (mixedCost44 ν C) (1/ν)
          ‖(U)⁻¹‖ 0 Kr0 sc)
        (((2*i+4:ℕ):ℝ)*(Bd'+Tw^(-2:ℝ))) (testRho ν (2*i+4) n ε (∑ ν',|a ν'|) H Qi κi τi Bd' Tw F 0
          (cperB ν n (2*i+4) ε Ac F)) B i P ≤ η0) (hη0 : 0 ≤ η0) :
    ∀ i ≤ m,∀ r ∈ Icc 0 B,∀ (φ : Ten J (2*i+4) →L[ℝ] ℝ) {cφ : ℝ},(∀ W,|φ W| ≤ cφ*‖W‖) → 0 ≤ cφ →
      b0*(facW i*|φ (grP U H a τ z (2*i+4) (recSlab U U⁻¹ ε b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL U⁻¹ 1) G) i P r))|) ≤
        cφ*(η0+b0*((((2*i+4:ℕ):ℝ)*(Bd'+Tw^(-2:ℝ)))*(2:ℝ)^(-(P:ℤ)))+
          b0*(facW i*testRho ν (2*i+4) n ε (∑ ν',|a ν'|) H Qi κi τi Bd' Tw F 0 (cperB ν n (2*i+4) ε Ac F))) := by
  set S0 := (((n:ℝ)*ε) • riseL U⁻¹ 1) G with hS0d
  have hnr : (0:ℝ)<n := by exact_mod_cast hn
  have hb00 : 0 ≤ b0 := by rw [hb0]; positivity
  have hχc : Continuous χ := continuous_iff_continuousAt.2 fun r => (hχd r).continuousAt
  have hXχ : 0 ≤ Xχ := (abs_nonneg _).trans (hX 0 ⟨le_rfl,hB⟩)
  have hXχ' : 0 ≤ Xχ' := (abs_nonneg _).trans (hX' 0 ⟨le_rfl,hB⟩)
  have hS00 : 0 ≤ ‖S0‖ := norm_nonneg _
  have hUi : ‖(U)⁻¹‖ ≤ 1/ν := hinv_norm hν hε hs
  have hrS : 0 ≤ rootShiftC ν ε := by unfold rootShiftC; positivity
  have hnB : (n:ℝ)*B ≤ Tst := by
    have : (0:ℝ) ≤ ((m:ℝ)+2*P+2)*(n*B+2*H) := by positivity
    nlinarith
  have decayB : ∀ u ∈ Icc (0:ℝ) (n*B),positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)) :=
    fun u hu => decay u ⟨hu.1,hu.2.trans hnB⟩
  -- the generator bounds of the recursion
  set X0 := x00 n ν ε C B Xχ ‖G‖
  set X0' := x00 n ν ε C B Xχ' ‖G‖
  have hx0 : 0 ≤ X0 := by simp only [X0]; unfold x00; positivity
  have hx0' : 0 ≤ X0' := by simp only [X0']; unfold x00; positivity
  set Bc := coarseB (riseK n ν ε C B) (b0*p*B) X0
  set Bc' := coarseB (riseK n ν ε C B) (b0*p*B) X0'
  have hBc : ∀ i l,0 ≤ Bc i l := coarseB_nonneg (fun i => riseK_nonneg _ _ _ _ _ i) (by positivity) hx0
  have hBc' : ∀ i l,0 ≤ Bc' i l := coarseB_nonneg (fun i => riseK_nonneg _ _ _ _ _ i) (by positivity) hx0'
  have hrecF0 : ∀ S0n,0 ≤ S0n → ∀ i l,0 ≤ recF n ν ε Bc Bc' sc b0 p Xχ S0n i l := fun S0n h i l =>
    recF_nonneg hBc hBc' hb00 hp (mul_nonneg hXχ h) i l
  -- sizes with `‖S_0‖`
  have hFo : ∀ i ≤ m,facW i*∑ l ∈ range (P+1),recF n ν ε Bc Bc' sc b0 p Xχ ‖S0‖ i l ≤ F := fun i hi =>
    le_trans (mul_le_mul_of_nonneg_left (sum_le_sum fun l _ => recF_mono_S0 hXχ hS0b i l) (facW_pos i).le) (hF i hi)
  have hF0 : 0 ≤ F := le_trans (mul_nonneg (facW_pos 0).le (sum_nonneg fun l _ => hrecF0 _ hS00 0 l))
    (hFo 0 (Nat.zero_le _))
  have h00 := rec00_rise hν hε hs hn b0 H sc a τ z hχc G (hsc 0) hc hB hX decayB
  have h00' := rec00_rise hν hε hs hn b0 H sc a τ z hχ' G (hsc 0) hc hB hX' decayB
  have hRF := rec_slab_F0_le hν hε hs m hn b0 H sc a τ z hχd hχ' hχ0 S0 hsc hc hB hb00 hp hX hX' hP decayB
    hx0 h00 hx0' h00'
  have hZF : ∀ r ∈ Icc 0 B,∀ i ≤ m,∀ l ≤ P,‖recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l r‖+
      Real.sqrt n*‖cSum (D)ᵀ (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l r)‖ ≤ F := by
    intro r hr i hi l hl
    refine (hRF i hi l r hr).trans ?_
    have h1 := single_le_sum (f:=fun l' => recF n ν ε Bc Bc' sc b0 p Xχ ‖S0‖ i l')
      (fun l' _ => hrecF0 _ hS00 i l') (mem_range.2 (Nat.lt_succ_of_le hl))
    have h2 := le_mul_of_one_le_left (sum_nonneg fun l' (_ : l' ∈ range (P+1)) => hrecF0 _ hS00 i l')
      (one_le_facW i)
    exact h1.trans (h2.trans (hFo i hi))
  have hσ2 : (0:ℝ) ≤ 2 := by norm_num
  have hmcC : 0 ≤ mixedCost44 ν C := (mixed_cost_pos hc).le
  have hC10 : 0 ≤ κR*1*κR := by positivity
  have hLk1 : 0 ≤ 2*((κR*1*κR)*(2*(1+1/μs))^3) := by positivity
  intro i hi r hrB φ cφ hφ hcφ
  set qi := testRho ν (2*i+4) n ε (∑ ν',|a ν'|) H Qi κi τi Bd' Tw F 0 (cperB ν n (2*i+4) ε Ac F) with hqid
  have hsa : 0 ≤ ∑ ν',|a ν'| := sum_nonneg fun _ _ => abs_nonneg _
  have hTw2 : 0 ≤ Tw^(-2:ℝ) := Real.rpow_nonneg hTw _
  have hδn : (0:ℝ) < (n:ℝ)^(-(1/8:ℝ)) := Real.rpow_pos_of_pos hnr _
  have hlay : ∀ j,0 ≤ layerB ν ε n ((n:ℝ)^(-(1/8:ℝ))) j F := fun j => Real.sqrt_nonneg _
  have hq0 : 0 ≤ qi := by
    have := rhoB_nonneg (j:=2*i+4) (sa:=∑ ν',|a ν'|) (rC:=rootShiftC ν ε) (Q:=Qi) (κ:=κi) (τ₀:=τi)
      (R:=(rgCut H κi τi n:ℝ)) (mL:=layerB ν ε n ((n:ℝ)^(-(1/8:ℝ))) (2*i+4) (F+Real.sqrt n*0)) (Bd:=Bd') (T:=Tw)
      (Cp:=cperB ν n (2*i+4) ε Ac F) (F:=F) hsa hrS hQi hH hF0 (Real.sqrt_nonneg _) hBd' hTw
      (cperB_nonneg hν hε hAc hF0) (Nat.cast_nonneg _)
    simp only [qi,testRho]; positivity
  have hPq : ∀ r ∈ Icc 0 B,∀ i' ≤ i,∀ l ≤ P,
      ‖grP U H a τ z (2*i'+4) (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i' l r)‖ ≤
        ((2*i+4:ℕ):ℝ)*(Bd'+Tw^(-2:ℝ))*‖recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i' l r‖+qi := by
    intro r' hr' i' hi' l hl
    set Z := recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i' l r'
    have hZ := hZF r' hr' i' (hi'.trans hi) l hl
    have hZn : ‖Z‖ ≤ F := by have := mul_nonneg (Real.sqrt_nonneg (n:ℝ)) (norm_nonneg (cSum (D)ᵀ Z)); linarith
    have hI := hins (rgCut H κi τi n) (2*i'+4) hδn Z hZ
    have hCp := hcper Z hδn hZ
    have hjj : 2*i'+4 ≤ 2*i+4 := by omega
    have hj : (((2*i'+4:ℕ)):ℝ) ≤ ((2*i+4:ℕ):ℝ) := by exact_mod_cast hjj
    have hj0 : (0:ℝ) ≤ ((2*i'+4:ℕ):ℝ) := Nat.cast_nonneg _
    -- the middle term is `rhoB`
    have em : ((2*i'+4:ℕ):ℝ)*(∑ i,|a i|)*(((2*i'+4:ℕ):ℝ)*((rootShiftC ν ε+Qi*Real.exp (2*H*κi)*
        Real.exp (-τi*(rgCut H κi τi n:ℝ)))*(2*H)*‖Z‖+2*(2*(rgCut H κi τi n:ℝ)+2)*
        layerB ν ε n ((n:ℝ)^(-(1/8:ℝ))) (2*i'+4) F))+(((2*i'+4:ℕ):ℝ)*(Bd'+Tw^(-2:ℝ))*H*‖cSum (perGen ν n M) Z‖)=
        rhoB (2*i'+4) (∑ ν',|a ν'|) H (rootShiftC ν ε) Qi κi τi (rgCut H κi τi n)
          (layerB ν ε n ((n:ℝ)^(-(1/8:ℝ))) (2*i'+4) F) Bd' Tw ‖cSum (perGen ν n M) Z‖ ‖Z‖ := by
      unfold rhoB; ring
    have r1 := rhoB_mono (j:=2*i'+4) (sa:=∑ ν',|a ν'|) (H:=H) (rC:=rootShiftC ν ε) (Q:=Qi) (κ:=κi) (τ₀:=τi)
      (R:=(rgCut H κi τi n:ℝ)) (Bd:=Bd') (T:=Tw) hsa hrS hQi hH (Nat.cast_nonneg _) hBd' hTw
      (le_refl (layerB ν ε n ((n:ℝ)^(-(1/8:ℝ))) (2*i'+4) F))
      (hCp.trans (cperB_mono_j hν hε hAc hF0 hjj)) hZn
    have r2 := rhoB_mono_j (sa:=∑ ν',|a ν'|) (H:=H) (rC:=rootShiftC ν ε) (Q:=Qi) (κ:=κi) (τ₀:=τi)
      (R:=(rgCut H κi τi n:ℝ)) (mL:=layerB ν ε n ((n:ℝ)^(-(1/8:ℝ))) (2*i'+4) F) (Bd:=Bd') (T:=Tw)
      (Cp:=cperB ν n (2*i+4) ε Ac F) (F:=F) hsa hrS hQi hH (Nat.cast_nonneg _) hBd' hTw hF0 (hlay _)
      (cperB_nonneg hν hε hAc hF0) hjj
    have r3 := rhoB_mono (j:=2*i+4) (sa:=∑ ν',|a ν'|) (H:=H) (rC:=rootShiftC ν ε) (Q:=Qi) (κ:=κi) (τ₀:=τi)
      (R:=(rgCut H κi τi n:ℝ)) (Bd:=Bd') (T:=Tw) hsa hrS hQi hH (Nat.cast_nonneg _) hBd' hTw
      (layerB_mono_j (n:=n) (δ:=(n:ℝ)^(-(1/8:ℝ))) hδn.le hrS hF0 hjj) (le_refl (cperB ν n (2*i+4) ε Ac F)) (le_refl F)
    have eq : testRho ν (2*i+4) n ε (∑ ν',|a ν'|) H Qi κi τi Bd' Tw F 0 (cperB ν n (2*i+4) ε Ac F)=
        rhoB (2*i+4) (∑ ν',|a ν'|) H (rootShiftC ν ε) Qi κi τi (rgCut H κi τi n)
          (layerB ν ε n ((n:ℝ)^(-(1/8:ℝ))) (2*i+4) F) Bd' Tw (cperB ν n (2*i+4) ε Ac F) F := by
      unfold testRho; rw [mul_zero,add_zero]
    have t1 : ((2*i'+4:ℕ):ℝ)*Bd'*‖Z‖ ≤ ((2*i+4:ℕ):ℝ)*Bd'*‖Z‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hj hBd') (norm_nonneg _)
    have t2 : ((2*i'+4:ℕ):ℝ)*Tw^(-2:ℝ)*‖Z‖ ≤ ((2*i+4:ℕ):ℝ)*Tw^(-2:ℝ)*‖Z‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hj hTw2) (norm_nonneg _)
    have t3 : ((2*i+4:ℕ):ℝ)*(Bd'+Tw^(-2:ℝ))*‖Z‖=((2*i+4:ℕ):ℝ)*Bd'*‖Z‖+((2*i+4:ℕ):ℝ)*Tw^(-2:ℝ)*‖Z‖ := by ring
    simp only [qi]
    rw [eq]
    have := hI
    rw [show ((2*i'+4:ℕ):ℝ)*Bd'*‖Z‖+(((2*i'+4:ℕ):ℝ)*(∑ i,|a i|)*(((2*i'+4:ℕ):ℝ)*((rootShiftC ν ε+Qi*Real.exp (2*H*κi)*
        Real.exp (-τi*(rgCut H κi τi n:ℝ)))*(2*H)*‖Z‖+2*(2*(rgCut H κi τi n:ℝ)+2)*
        layerB ν ε n ((n:ℝ)^(-(1/8:ℝ))) (2*i'+4) F))+(((2*i'+4:ℕ):ℝ)*(Bd'+Tw^(-2:ℝ))*H*‖cSum (perGen ν n M) Z‖+
        ((2*i'+4:ℕ):ℝ)*Tw^(-2:ℝ)*‖Z‖))=((2*i'+4:ℕ):ℝ)*Bd'*‖Z‖+
        (((2*i'+4:ℕ):ℝ)*(∑ i,|a i|)*(((2*i'+4:ℕ):ℝ)*((rootShiftC ν ε+Qi*Real.exp (2*H*κi)*
        Real.exp (-τi*(rgCut H κi τi n:ℝ)))*(2*H)*‖Z‖+2*(2*(rgCut H κi τi n:ℝ)+2)*
        layerB ν ε n ((n:ℝ)^(-(1/8:ℝ))) (2*i'+4) F))+(((2*i'+4:ℕ):ℝ)*(Bd'+Tw^(-2:ℝ))*H*‖cSum (perGen ν n M) Z‖))+
        ((2*i'+4:ℕ):ℝ)*Tw^(-2:ℝ)*‖Z‖ by ring,em] at this
    linarith
  have hTi : ((i:ℝ)+2*P+3)*(n*B+2*H) ≤ Tst := by
    have : (i:ℝ) ≤ m := by exact_mod_cast hi
    have : (0:ℝ) ≤ n*B+2*H := by positivity
    nlinarith
  have hYb := last_rd_Y hν hε hs hn dd b0 H sc a τ z hχd hχ' hχ0 G hG i P (Tst1:=Tst1) (pg:=p)
    (p:=((2*i+4:ℕ):ℝ)*(Bd'+Tw^(-2:ℝ))) (q:=qi) (Tst:=Tst) (Rd:=Rd) (Kr0:=Kr0)
    hb0 hH hτH hsc hc1 hN1 hc hB hp (mul_nonneg (Nat.cast_nonneg _) (add_nonneg hBd' hTw2)) hq0 (fun i' hi' => hP i' (hi'.trans hi)) hX hX' hL
    hLip hTi decay hTst1 decay1 hUB hU1 hRd hCl hμ hκ hloc hμs hκR hΨ hΦ hKr0 (fun i' hi' => hKr i' (hi'.trans hi))
    hPq r hrB
  have hγ0 : 0 ≤ 6*((2*i+4:ℕ):ℝ)*(∫ s in (0)..Ustar n,kerG (2*((κR*1*κR)*(2*(1+1/μs))^3)) (mixedCost44 ν C1)
      ‖(U)⁻¹‖ 1 s) := by
    have hU0 : 0 ≤ Ustar n := by unfold Ustar; positivity
    have : 0 ≤ ∫ s in (0)..Ustar n,kerG (2*((κR*1*κR)*(2*(1+1/μs))^3)) (mixedCost44 ν C1) ‖(U)⁻¹‖ 1 s :=
      intervalIntegral.integral_nonneg hU0 fun s _ => by
        have := (mixed_cost_pos (ν:=ν) hc1).le
        unfold kerG; exact mul_nonneg (mul_nonneg hLk1 (mul_nonneg this (by positivity))) (by positivity)
    positivity
  have hdn : ∀ i' ∈ range i,∀ l ∈ range (P+1),0 ≤ descTestB ν n i' l ε b0 B C p Xχ Xχ' ‖S0‖
      ‖G‖ (∑ ν',|a ν'|) 1 (κR*1*κR) μs Rd Cl κ μ (2*((κR*1*κR)*(2*(1+1/μs))^3)) (mixedCost44 ν C) (1/ν)
      ‖(U)⁻¹‖ 0 Kr0 sc := by
    intro i' hi' l hl
    have hd := desc_test_pt hν hε hs hn dd b0 H sc a τ z hχd hχ' hχ0 G hG i P (σ:=1) (mc:=mixedCost44 ν C)
      (a0:=1/ν) (Ss:=1) (Sl:=1) (κS:=1) (δ:=0) (Lk:=2*((κR*1*κR)*(2*(1+1/μs))^3)) hb0 hH hτH hsc hc hB hp
      (fun i'' hi'' => hP i'' (hi''.trans hi)) hX hX' hTi decay hUB hRd hCl hμ hκ hloc zero_le_one
      mat_norm_one_le mat_norm_one_le hμs hκR zero_le_one hΨ hΦ (cloc_one μs) hLk1 hmcC
      (fun t ht => (ker_decay_S hν hε hs hc decay zero_le_one mat_norm_one_le (by positivity) hμs
        (fun i0 q0 l0 => phys_loc U hμs.le hΨ (cloc_one μs) hΦ hκR zero_le_one hκR i0 q0 l0) ht.1 (ht.2.trans hnB)).trans
        (kerG_mono_a hLk1 hmcC (norm_nonneg ((U)⁻¹)) hUi t))
      (by simp) hKr0 (fun i'' hi'' => hKr i'' (hi''.trans hi)) i' (mem_range.1 hi') l
      (Nat.lt_succ_iff.1 (mem_range.1 hl)) 0 ⟨le_rfl,hB⟩
    exact (norm_nonneg _).trans hd
  set c1 := lastSrcC n b0 ‖G‖ (wS 1 (κR*1*κR) μs 1) (srcK ν C1 G) (srcK ν C G) Lχ Xχ B N1 with hc1d
  set γ := 6*((2*i+4:ℕ):ℝ)*(∫ s in (0)..Ustar n,kerG (2*((κR*1*κR)*(2*(1+1/μs))^3)) (mixedCost44 ν C1) ‖(U)⁻¹‖ 1 s) with hγd
  set Ed := ∑ i' ∈ range i,∑ l ∈ range (P+1),descTestB ν n i' l ε b0 B C p Xχ Xχ' ‖S0‖
    ‖G‖ (∑ ν',|a ν'|) 1 (κR*1*κR) μs Rd Cl κ μ (2*((κR*1*κR)*(2*(1+1/μs))^3)) (mixedCost44 ν C) (1/ν)
    ‖(U)⁻¹‖ 0 Kr0 sc with hEdd
  set pq := ((2*i+4:ℕ):ℝ)*(Bd'+Tw^(-2:ℝ)) with hpqd
  have hpq0 : 0 ≤ pq := mul_nonneg (Nat.cast_nonneg _) (add_nonneg hBd' hTw2)
  have hEd0 : 0 ≤ Ed := sum_nonneg fun i' hi' => sum_nonneg fun l hl => hdn i' hi' l hl
  have hEle : Ed ≤ ∑ i' ∈ range i,∑ l ∈ range (P+1),descTestB ν n i' l ε b0 B C p Xχ Xχ' S0b
      ‖G‖ (∑ ν',|a ν'|) 1 (κR*1*κR) μs Rd Cl κ μ (2*((κR*1*κR)*(2*(1+1/μs))^3)) (mixedCost44 ν C) (1/ν)
      ‖(U)⁻¹‖ 0 Kr0 sc :=
    sum_le_sum fun i' _ => sum_le_sum fun l _ => descTestB_mono_S0 ν n i' l (Xχ:=Xχ) (Xχ':=Xχ')
      (Gn:=‖G‖) (Sa:=∑ ν',|a ν'|) (σ:=1) (Cs:=κR*1*κR) (μs:=μs) (R:=Rd) (Cl:=Cl) (κ:=κ) (μ:=μ)
      (Lk:=2*((κR*1*κR)*(2*(1+1/μs))^3)) (mc:=mixedCost44 ν C) (a0:=1/ν) (ai:=‖(U)⁻¹‖) (δ:=0) (Kr0:=Kr0) sc
      hε hb00 hB hc hp hXχ hXχ' (norm_nonneg _) zero_le_one hLk1 hmcC hKr0 hC10 hμs hS00 hS0b
  have hmE := lastInsB_mono_E (c1:=c1) (i:=i) (P:=P) hb00 hσ2 hγ0 hpq0 hq0 hB hEd0 hEle
  have hη := hmE.trans (hη4 i hi)
  set Y := lastInsA b0 c1 Ed qi i P/lastInsRate b0 γ pq*(Real.exp (lastInsRate b0 γ pq*B)-1) with hYd
  set y2 : ℝ := (2:ℝ)^(-(P:ℤ)) with hy2d
  have hy20 : 0 ≤ y2 := by positivity
  have hfw := (facW_pos i).le
  set Z := recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i P r with hZd
  have hZ : facW i*‖Z‖ ≤ y2*Real.sqrt Y := by
    have := hYb; rwa [norm_smul,Real.norm_eq_abs,abs_of_pos (facW_pos i)] at this
  have hPZ := hPq r hrB i le_rfl P le_rfl
  have h1 : |φ (grP U H a τ z (2*i+4) Z)| ≤ cφ*(pq*‖Z‖+qi) := (hφ _).trans (mul_le_mul_of_nonneg_left hPZ hcφ)
  have key : b0*(pq*(y2*Real.sqrt Y)) ≤ η0+b0*(pq*y2) := by
    by_cases hY : 0 ≤ Y
    · have hs : Real.sqrt Y ≤ 1+Y := by nlinarith [Real.sq_sqrt hY,Real.sqrt_nonneg Y]
      have hL : b0*(pq*(y2*Y)) ≤ lastInsB b0 2 c1 γ Ed pq qi B i P := by
        show _ ≤ 4*b0*2^(2*i+4)*(pq*(y2*Y)+Real.sqrt Y*(facW i*qi))
        have h4 : (1:ℝ) ≤ 4*2^(2*i+4) := by
          have := one_le_pow₀ (M₀:=ℝ) (a:=2) (by norm_num) (n:=2*i+4); linarith
        have hX0 : 0 ≤ pq*(y2*Y) := by positivity
        have hX1 : 0 ≤ Real.sqrt Y*(facW i*qi) := by positivity
        nlinarith [mul_nonneg hb00 hX0,mul_nonneg hb00 hX1,mul_nonneg (mul_nonneg hb00 hX0) (by linarith : (0:ℝ) ≤ 4*2^(2*i+4)-1)]
      have : b0*(pq*(y2*Real.sqrt Y)) ≤ b0*(pq*(y2*(1+Y))) := by gcongr
      nlinarith
    · have e : Real.sqrt Y=0 := Real.sqrt_eq_zero'.2 (le_of_not_ge hY)
      rw [e,mul_zero,mul_zero,mul_zero]
      have : 0 ≤ b0*(pq*y2) := by positivity
      linarith
  calc b0*(facW i*|φ (grP U H a τ z (2*i+4) Z)|) ≤ b0*(facW i*(cφ*(pq*‖Z‖+qi))) := by gcongr
    _ = cφ*(b0*(pq*(facW i*‖Z‖))+b0*(facW i*qi)) := by ring
    _ ≤ cφ*(b0*(pq*(y2*Real.sqrt Y))+b0*(facW i*qi)) := by gcongr
    _ ≤ cφ*(η0+b0*(pq*y2)+b0*(facW i*qi)) := mul_le_mul_of_nonneg_left (by linarith [key]) hcφ

end slab

open Filter Topology
open scoped InnerProductSpace

variable {nS : ℕ → ℕ}

set_option maxHeartbeats 8000000 in
/-- **The errors of the last insertion read on the test are `K8Small`**, uniformly in the level. -/
theorem last_k8 (hn : Tendsto nS atTop atTop) {ν : ℝ} (p : 0<ν) {ℓ1 : ℝ} (hℓ : 0 ≤ ℓ1) (εS : ℕ → ℝ)
    (hε0 : ∀ k,0 ≤ εS k) (hnε : ∀ k,(nS k:ℝ)*εS k^2 ≤ ℓ1) {c Cg Dχ C0 : ℝ} (hc : 0 ≤ c) (hDχ : 0 ≤ Dχ)
    (hC0 : 0 ≤ C0) (HS : ℕ → ℝ) (hH0 : ∀ k,0 ≤ HS k) (hH : Coarse nS HS)
    (saS : ℕ → ℝ) (hsa0 : ∀ k,0 ≤ saS k) (hsa : ∀ᶠ k in atTop,saS k ≤ Real.exp (C0*((cutDegree (nS k):ℝ)*cutU (nS k))))
    (UinS : ℕ → ℝ) (hU : ∀ k,0 ≤ UinS k ∧ UinS k ≤ 1/ν) (YS : ℕ → ℝ) (hY : Coarse nS YS)
    {Ac μs κR Qi κi τi Bd' Cl κ μ : ℝ} (hAc : 0 ≤ Ac) (hμs : 0<μs) (hκR : 0 ≤ κR) (hQi : 0 ≤ Qi)
    (hκi : 0 ≤ κi) (hτi : 0<τi) (hBd' : 0 ≤ Bd') (hCl : 0 ≤ Cl) (hκ : 0 ≤ κ) (hμ : 0<μ)
    (Fk : ℕ → ℝ) (hFk : ∀ k,Fk k=facW (mTest (nS k))*(((Pstar (nS k):ℝ)+1)*max (YS k) 0))
    (qk : ℕ → ℕ → ℝ) (hqk : ∀ k i,qk k i=testRho ν (2*i+4) (nS k) (εS k) (saS k) (HS k) Qi κi τi Bd' (Tst (nS k))
      (Fk k) 0 (cperB ν (nS k) (2*i+4) (εS k) Ac (Fk k)))
    (lastk : ℕ → ℕ → ℝ) (hlastk : ∀ k i,lastk k i=lastInsB ((nS k:ℝ)*εS k^2) 2
      (lastSrcC (nS k) ((nS k:ℝ)*εS k^2) 1 (wS 1 (κR*1*κR) μs 1) (srcK1 ν (Real.exp (c*(1+1)))) (srcK1 ν (testCL c (HS k) (nS k))) (Dχ/testB (nS k)) 1 (testB (nS k)) (nS k))
      (6*((2*i+4:ℕ):ℝ)*(∫ s in (0)..Ustar (nS k),kerG (2*((κR*1*κR)*(2*(1+1/μs))^3)) (mixedCost44 ν (Real.exp (c*(1+1)))) (UinS k) 1 s))
      (∑ i' ∈ range i,∑ l ∈ range (Pstar (nS k)+1),descTestB ν (nS k) i' l (εS k) ((nS k:ℝ)*εS k^2) (testB (nS k)) (testCL c (HS k) (nS k)) (testp Cg (nS k)) 1 (Dχ/testB (nS k))
        (|(nS k:ℝ)*εS k| * raiseCost ν 1) 1 (saS k) 1 (κR*1*κR) μs ((nS k:ℝ)^((1:ℝ)/20)) Cl κ μ (2*((κR*1*κR)*(2*(1+1/μs))^3)) (mixedCost44 ν (testCL c (HS k) (nS k))) (1/ν) (UinS k) 0 (testKr0 ν ℓ1 (testCL c (HS k) (nS k)) (nS k))
        (scTest (nS k)))
      (((2*i+4:ℕ):ℝ)*(Bd'+Tst (nS k)^(-2:ℝ))) (qk k i) (testB (nS k)) i (Pstar (nS k))) :
    K8Small nS (fun k => ∑ i ∈ range (mTest (nS k)+1),(max (lastk k i) 0+
      (nS k:ℝ)*εS k^2*((((2*i+4:ℕ):ℝ)*(Bd'+Tst (nS k)^(-2:ℝ)))*(2:ℝ)^(-(Pstar (nS k):ℤ)))+
      (nS k:ℝ)*εS k^2*(facW i*qk k i))) := by
  classical
  obtain ⟨C1s,hC1s,hCL1,hCLc,hp,hBc,hX1,hX2,hXc,hKr,hq,-⟩ :=
    test_scale_facts hn (ν:=ν) hℓ εS hε0 hnε (Cg:=Cg) hc hDχ HS hH0 hH
  have eK : ∀ᶠ k in atTop,(1:ℝ) ≤ cutDegree (nS k) := (cutDegree_seq hn).eventually (eventually_ge_atTop 1)
  have hB0 : ∀ k,0 ≤ testB (nS k) := fun k => by linarith [one_le_testB (nS k)]
  have hCLp : ∀ k,0 < testCL c (HS k) (nS k) := fun k => Real.exp_pos _
  have hmS := coarse_mTest (nS:=nS) hn
  have hPS := coarse_Pstar1 (nS:=nS) hn
  have hm34 : ∀ k,(mTest (nS k):ℝ) ≤ 34*(1+(cutDegree (nS k):ℝ)) := fun k => mTest_lin _
  have hmSt : ∀ k,mTest (nS k)+4 ≤ mStar (nS k) := fun k => mTest_le _
  have hsaC : Coarse nS saS := (coarse_Tst_rpow hn hC0).mono (by
    filter_upwards [hsa] with k hk
    rw [abs_of_nonneg (hsa0 k),abs_of_nonneg (by unfold Tst; positivity)]
    refine hk.trans (le_of_eq ?_)
    unfold Tst; rw [← Real.exp_mul]; ring_nf)
  have hY0 : ∀ k,0 ≤ max (YS k) 0 := fun k => le_max_right _ _
  have hYm : Coarse nS (fun k => max (YS k) 0) := hY.mono (Eventually.of_forall fun k => by
    rw [abs_of_nonneg (hY0 k)]; exact max_le (le_abs_self _) (abs_nonneg _))
  have hF0 : ∀ k,0 ≤ Fk k := fun k => by rw [hFk]; have := (facW_pos (mTest (nS k))).le; positivity
  have hFc : Coarse nS Fk := by
    have := ((coarse_facW hn (fun k => mTest (nS k)) (Eventually.of_forall fun k => by show mTest (nS k) ≤ mStar (nS k)+1; have := hmSt k; omega)).mul hn
      (hPS.mul hn hYm))
    exact this.mono (Eventually.of_forall fun k => by rw [hFk])
  have hb0 : ∀ k,0 ≤ (nS k:ℝ)*εS k^2 ∧ (nS k:ℝ)*εS k^2 ≤ ℓ1 := fun k => ⟨by have := hε0 k; positivity,hnε k⟩
  have hkA : ∀ iS : ℕ → ℕ,(∀ k,iS k ≤ mTest (nS k)) → ∀ᶠ k in atTop,(iS k:ℝ)+4 ≤ 1*((mStar (nS k):ℝ)+1) :=
    fun iS hi => Eventually.of_forall fun k => by
      have := hi k; have := hmSt k
      have : ((iS k+4:ℕ):ℝ) ≤ mStar (nS k) := by exact_mod_cast (by omega : iS k+4 ≤ mStar (nS k))
      push_cast at this; linarith
  have hiC : ∀ iS : ℕ → ℕ,(∀ k,iS k ≤ mTest (nS k)) → Coarse nS (fun k => (iS k:ℝ)) := fun iS hi =>
    hmS.mono (Eventually.of_forall fun k => by
      rw [abs_of_nonneg (Nat.cast_nonneg _),abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hi k)
  have hTst1 : ∀ k,1 ≤ Tst (nS k) := fun k => Real.one_le_exp (by
    have := cutU_nonneg (nS k); positivity)
  -- the descent sums
  have hnpos : ∀ k,0 ≤ (nS k:ℝ) := fun k => Nat.cast_nonneg _
  have dB := negl_desc_sums hn p hℓ εS hε0 hnε (Cg:=Cg) hc hDχ hC0 HS hH0 hH saS hsa0 hsa (σ:=1) (Cs:=κR*1*κR)
    (μs:=μs) zero_le_one (Lk:=2*((κR*1*κR)*(2*(1+1/μs))^3)) (by positivity) hCl hκ hμ
    (fun k => mixedCost44 ν (testCL c (HS k) (nS k))) (fun k => (mixed_cost_pos (hCLp k)).le)
    (coarse_mixed hn ν hCLp hCLc) UinS hU (fun _ => 0) (fun _ => 0) (Coarse.const hn 0) (fun _ => le_rfl)
    (fun k => by simp) (by positivity) hμs
  -- the last insertions
  have hNcoarse : ∀ {f : ℕ → ℝ},Negl nS f → Coarse nS f := fun {f} hf =>
    coarse_of_bdd (nS:=nS) hn (C:=1) (((hf.tendsto hn).abs).eventually (Iic_mem_nhds (by norm_num : |(0:ℝ)| < 1)) |>.mono
      fun k hk => by simpa using hk)
  have hjC : ∀ iS : ℕ → ℕ,(∀ k,iS k ≤ mTest (nS k)) → Coarse nS (fun k => ((2*iS k+4:ℕ):ℝ)) := fun iS hi =>
    (((Coarse.const hn 2).mul hn (hiC iS hi)).add hn (Coarse.const hn 4)).mono (Eventually.of_forall fun k => by
      rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]; push_cast; exact le_rfl)
  have hrS : ∀ k,0 ≤ rootShiftC ν (εS k) := fun k => by unfold rootShiftC; have := hε0 k; positivity
  have hq0 : ∀ k i,0 ≤ qk k i := fun k i => by
    rw [hqk]; unfold testRho
    exact rhoB_nonneg (hsa0 k) (hrS k) hQi (hH0 k) (hF0 k) (Real.sqrt_nonneg _) hBd' (by linarith [hTst1 k])
      (cperB_nonneg p (hε0 k) hAc (hF0 k)) (Nat.cast_nonneg _)
  have hqN : ∀ iS : ℕ → ℕ,(∀ k,iS k ≤ mTest (nS k)) → Negl nS (fun k => qk k (iS k)) := by
    intro iS hi
    have hmL := negl_layerB hn p (FS:=fun k => Fk k+Real.sqrt (nS k)*0) (fun k => 2*iS k+4) hℓ hε0 hnε
      (fun k => by simp [hF0 k]) (hFc.mono (Eventually.of_forall fun k => by simp)) (hjC iS hi)
    have hCp := negl_cper hn p (FS:=Fk) (fun k => 2*iS k+4) (A:=Ac) hℓ hε0 hnε hF0 hFc (hjC iS hi)
    have h := negl_rhoB hn (ν:=ν) (fun k => 2*iS k+4) (hjC iS hi) (FS:=Fk) (TS:=fun k => Tst (nS k))
      (mLS:=fun k => layerB ν (εS k) (nS k) ((nS k:ℝ)^(-(1/8:ℝ))) (2*iS k+4) (Fk k+Real.sqrt (nS k)*0))
      (CpS:=fun k => cperB ν (nS k) (2*iS k+4) (εS k) Ac (Fk k)) hQi hκi hτi hBd'
      hℓ hε0 hnε hsa0 hsaC hH0 hH hF0 hFc hmL hCp
      hTst1
    exact h.mono (Eventually.of_forall fun k => le_of_eq (by rw [hqk]; unfold testRho; rfl))
  have hLk1 : (0:ℝ) ≤ 2*((κR*1*κR)*(2*(1+1/μs))^3) := by positivity
  have hmc1 : 0 ≤ mixedCost44 ν (Real.exp (c*(1+1))) := (mixed_cost_pos (Real.exp_pos _)).le
  have hwS1 : 0 ≤ wS 1 (κR*1*κR) μs 1 := by unfold wS; positivity
  have hK1 := srcK1_nonneg ν (Real.exp_pos (c*(1+1)))
  have hKk : ∀ k,0 ≤ srcK1 ν (testCL c (HS k) (nS k)) := fun k => srcK1_nonneg ν (hCLp k)
  have hXp0 : ∀ k,0 ≤ Dχ/testB (nS k) := fun k => div_nonneg hDχ (hB0 k)
  have hTail0 : ∀ k,0 ≤ srcTailB (nS k) ((nS k:ℝ)*εS k^2) 1 (wS 1 (κR*1*κR) μs 1) (srcK1 ν (Real.exp (c*(1+1))))
      (srcK1 ν (testCL c (HS k) (nS k))) (Dχ/testB (nS k)) 1 (testB (nS k)) (nS k) := fun k => by
    have := hB0 k; have := hKk k; have := hXp0 k; have := (hb0 k).1
    have hd := (delay193_pos (hnpos k)).le
    unfold srcTailB srcRemB; positivity
  have hTailN := negl_srcTail hn (a:=1) one_pos (b0S:=fun k => (nS k:ℝ)*εS k^2) (GS:=fun _ => 1)
    (wS':=fun _ => wS 1 (κR*1*κR) μs 1) (K1S:=fun _ => srcK1 ν (Real.exp (c*(1+1))))
    (KS:=fun k => srcK1 ν (testCL c (HS k) (nS k))) (LS:=fun k => Dχ/testB (nS k)) (CS:=fun _ => 1)
    (BS:=fun k => testB (nS k)) (N1S:=fun k => (nS k:ℝ)) hB0
    (coarse_of_bdd (nS:=nS) hn (C:=ℓ1) (Eventually.of_forall fun k => by rw [abs_of_nonneg (hb0 k).1]; exact hnε k))
    (Coarse.const hn 1) (Coarse.const hn _) (Coarse.const hn _) (coarse_srcK1 hn ν hCLp hCLc)
    (coarse_of_bdd (nS:=nS) hn (C:=Dχ) (Eventually.of_forall fun k => by
      rw [abs_of_nonneg (hXp0 k)]; exact div_le_self hDχ (one_le_testB _)))
    (Coarse.const hn 1) hBc
    ((coarse_expB hn hℓ _ (fun k => testB_le _)).mono (Eventually.of_forall fun k => by
      rw [abs_of_pos (Real.exp_pos _),abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.2 (by have := hB0 k; nlinarith [hnε k])))
    (fun k => by simp)
  have hTail1 : ∀ᶠ k in atTop,srcTailB (nS k) ((nS k:ℝ)*εS k^2) 1 (wS 1 (κR*1*κR) μs 1) (srcK1 ν (Real.exp (c*(1+1))))
      (srcK1 ν (testCL c (HS k) (nS k))) (Dχ/testB (nS k)) 1 (testB (nS k)) (nS k) ≤ 1 :=
    ((hTailN.tendsto hn).eventually (Iic_mem_nhds (by norm_num : (0:ℝ) < 1)))
  have h4P : Coarse nS (fun k => (4:ℝ)^(Pstar (nS k))) := by
    refine coarse_of_le_exp hn (C:=4) (by norm_num) ?_
    filter_upwards [eK] with k hK
    have hu := cutU_ge_one hK
    have hP := Pstar_le' (nS k)
    have h := poly_mono_29 hK hu
    have h8 : (cutDegree (nS k):ℝ)^8*cutU (nS k)^2 ≤ (cutDegree (nS k):ℝ)^9*cutU (nS k)^2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK (by norm_num)) (by positivity)
    rw [abs_of_nonneg (by positivity)]
    have e4 : (4:ℝ) ≤ Real.exp 2 := by
      have := Real.add_one_le_exp (1:ℝ); have h2 : Real.exp 2 = Real.exp 1*Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    calc (4:ℝ)^(Pstar (nS k)) ≤ (Real.exp 2)^(Pstar (nS k)) := pow_le_pow_left₀ (by norm_num) e4 _
      _ = Real.exp (2*(Pstar (nS k):ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ _ := Real.exp_le_exp.2 (by linarith [h.2.1])
  have hLast : ∀ iS : ℕ → ℕ,(∀ k,iS k ≤ mTest (nS k)) → K8Small nS (fun k => lastk k (iS k)) := by
    intro iS hi
    set A0 : ℝ := 2*(2*(ℓ1*(wS 1 (κR*1*κR) μs 1*srcK1 ν (Real.exp (c*(1+1))))*13)+1/2)+1 with hA0d
    have hEN := dB.2 iS hi
    have hEC := hNcoarse hEN
    have hQN := hqN iS hi
    have hQC := hNcoarse hQN
    have hG : Negl nS (fun k => (((iS k:ℝ)+1)*((Pstar (nS k):ℝ)+1)*4^(Pstar (nS k))*facW (iS k)^2)*
        ((∑ i' ∈ range (iS k),∑ l ∈ range (Pstar (nS k)+1),descTestB ν (nS k) i' l (εS k) ((nS k:ℝ)*εS k^2)
          (testB (nS k)) (testCL c (HS k) (nS k)) (testp Cg (nS k)) 1 (Dχ/testB (nS k))
          (|(nS k:ℝ)*εS k| * raiseCost ν 1) 1 (saS k) 1 (κR*1*κR) μs ((nS k:ℝ)^((1:ℝ)/20)) Cl κ μ
          (2*((κR*1*κR)*(2*(1+1/μs))^3)) (mixedCost44 ν (testCL c (HS k) (nS k))) (1/ν) (UinS k) 0
          (testKr0 ν ℓ1 (testCL c (HS k) (nS k)) (nS k)) (scTest (nS k)))^2+ℓ1*qk k (iS k)^2)) := by
      have hc1 : Coarse nS (fun k => ((iS k:ℝ)+1)*((Pstar (nS k):ℝ)+1)*4^(Pstar (nS k))*facW (iS k)^2) :=
        ((((hiC iS hi).add hn (Coarse.const hn 1)).mul hn hPS).mul hn h4P).mul hn
          ((coarse_facW hn iS (Eventually.of_forall fun k => by have := hi k; have := hmSt k; omega)).pow hn 2)
      have hs : Negl nS (fun k => (∑ i' ∈ range (iS k),∑ l ∈ range (Pstar (nS k)+1),descTestB ν (nS k) i' l (εS k)
          ((nS k:ℝ)*εS k^2) (testB (nS k)) (testCL c (HS k) (nS k)) (testp Cg (nS k)) 1 (Dχ/testB (nS k))
          (|(nS k:ℝ)*εS k| * raiseCost ν 1) 1 (saS k) 1 (κR*1*κR) μs ((nS k:ℝ)^((1:ℝ)/20)) Cl κ μ
          (2*((κR*1*κR)*(2*(1+1/μs))^3)) (mixedCost44 ν (testCL c (HS k) (nS k))) (1/ν) (UinS k) 0
          (testKr0 ν ℓ1 (testCL c (HS k) (nS k)) (nS k)) (scTest (nS k)))^2+ℓ1*qk k (iS k)^2) :=
        ((hEN.mul_coarse hn hEC).add hn ((hQN.mul_coarse hn hQC).mul_coarse hn (Coarse.const hn ℓ1))).mono
          (Eventually.of_forall fun k => le_of_eq (by ring_nf))
      exact (hs.mul_coarse hn hc1).mono (Eventually.of_forall fun k => le_of_eq (by ring_nf))
    have hG1 := (hG.tendsto hn).eventually (Iic_mem_nhds (by norm_num : (0:ℝ) < 1))
    have h := k8Small_lastInsB hn iS (C2:=34) (Cγ:=6*(2*((κR*1*κR)*(2*(1+1/μs))^3)*mixedCost44 ν (Real.exp (c*(1+1)))*
        ((1/ν)^4*1^2)*13)) (b1:=ℓ1) (σ:=2) (Bd:=Bd'+1) (A0:=A0) (by norm_num) (by positivity) hℓ (by positivity)
      (by positivity) (Eventually.of_forall fun k => by
        have h1 : (iS k:ℝ) ≤ mTest (nS k) := (by exact_mod_cast hi k)
        linarith [hm34 k])
      (Eventually.of_forall fun k => by have := hi k; have := hmSt k; omega)
      (b0S:=fun k => (nS k:ℝ)*εS k^2) hb0
      (γS:=fun k => 6*((2*iS k+4:ℕ):ℝ)*(∫ s in (0)..Ustar (nS k),kerG (2*((κR*1*κR)*(2*(1+1/μs))^3))
        (mixedCost44 ν (Real.exp (c*(1+1)))) (UinS k) 1 s))
      (fun k => by
        have hU0 : 0 ≤ Ustar (nS k) := by unfold Ustar; positivity
        have : 0 ≤ ∫ s in (0)..Ustar (nS k),kerG (2*((κR*1*κR)*(2*(1+1/μs))^3))
            (mixedCost44 ν (Real.exp (c*(1+1)))) (UinS k) 1 s :=
          intervalIntegral.integral_nonneg hU0 fun s _ => kerG_nonneg hLk1 hmc1 s
        positivity)
      (Eventually.of_forall fun k => by
        have hU0 : 0 ≤ Ustar (nS k) := by unfold Ustar; positivity
        have h1 := kerG_tail_le (a:=UinS k) (σ:=1) hLk1 hmc1 le_rfl hU0
        have h2 : (UinS k)^4 ≤ (1/ν)^4 := pow_le_pow_left₀ (hU k).1 (hU k).2 4
        have h3 : (1+(0:ℝ))^(-((1:ℝ)/13)) = 1 := by simp
        rw [h3] at h1
        have h4 : 2*((κR*1*κR)*(2*(1+1/μs))^3)*mixedCost44 ν (Real.exp (c*(1+1)))*((UinS k)^4*1^2)*(13*1) ≤
            2*((κR*1*κR)*(2*(1+1/μs))^3)*mixedCost44 ν (Real.exp (c*(1+1)))*((1/ν)^4*1^2)*13 := by
          have := mul_le_mul_of_nonneg_left h2 (mul_nonneg hLk1 hmc1); nlinarith
        have h5 := h1.trans h4
        have h6 : (0:ℝ) ≤ ((2*iS k+4:ℕ):ℝ) := Nat.cast_nonneg _
        calc 6*((2*iS k+4:ℕ):ℝ)*(∫ s in (0)..Ustar (nS k),kerG (2*((κR*1*κR)*(2*(1+1/μs))^3))
              (mixedCost44 ν (Real.exp (c*(1+1)))) (UinS k) 1 s)
            ≤ 6*((2*iS k+4:ℕ):ℝ)*(2*((κR*1*κR)*(2*(1+1/μs))^3)*mixedCost44 ν (Real.exp (c*(1+1)))*
              ((1/ν)^4*1^2)*13) := mul_le_mul_of_nonneg_left h5 (by positivity)
          _ = _ := by ring)
      (pS:=fun k => ((2*iS k+4:ℕ):ℝ)*(Bd'+Tst (nS k)^(-2:ℝ)))
      (fun k => mul_nonneg (Nat.cast_nonneg _) (add_nonneg hBd' (Real.rpow_nonneg (by linarith [hTst1 k]) _)))
      (Eventually.of_forall fun k => mul_le_mul_of_nonneg_left (by
        have := Real.rpow_le_one_of_one_le_of_nonpos (hTst1 k) (show (-2:ℝ) ≤ 0 by norm_num); linarith)
        (Nat.cast_nonneg _))
      (qS:=fun k => qk k (iS k)) (fun k => hq0 k (iS k)) hQN
      (c1S:=fun k => lastSrcC (nS k) ((nS k:ℝ)*εS k^2) 1 (wS 1 (κR*1*κR) μs 1) (srcK1 ν (Real.exp (c*(1+1))))
        (srcK1 ν (testCL c (HS k) (nS k))) (Dχ/testB (nS k)) 1 (testB (nS k)) (nS k))
      (ES:=fun k => ∑ i' ∈ range (iS k),∑ l ∈ range (Pstar (nS k)+1),descTestB ν (nS k) i' l (εS k)
          ((nS k:ℝ)*εS k^2) (testB (nS k)) (testCL c (HS k) (nS k)) (testp Cg (nS k)) 1 (Dχ/testB (nS k))
          (|(nS k:ℝ)*εS k| * raiseCost ν 1) 1 (saS k) 1 (κR*1*κR) μs ((nS k:ℝ)^((1:ℝ)/20)) Cl κ μ
          (2*((κR*1*κR)*(2*(1+1/μs))^3)) (mixedCost44 ν (testCL c (HS k) (nS k))) (1/ν) (UinS k) 0
          (testKr0 ν ℓ1 (testCL c (HS k) (nS k)) (nS k)) (scTest (nS k)))
      (fun k => by
        unfold lastInsA lastSrcC
        have := hTail0 k; have := (hb0 k).1; have := hq0 k (iS k)
        positivity)
      ?_ (BS:=fun k => testB (nS k)) hB0
      (eK.mono fun k hK => by unfold testB; exact max_le (by exact_mod_cast hK) le_rfl)
    · exact h.mono (Eventually.of_forall fun k => le_of_eq (by rw [hlastk]))
    · filter_upwards [hTail1,hG1] with k hk hg
      unfold lastInsA lastSrcC
      have hb := hb0 k
      have e1 : 2*1*(|(nS k:ℝ)*εS k^2| * (wS 1 (κR*1*κR) μs 1*srcK1 ν (Real.exp (c*(1+1))))*13)*1^2 ≤
          2*(ℓ1*(wS 1 (κR*1*κR) μs 1*srcK1 ν (Real.exp (c*(1+1))))*13) := by
        rw [abs_of_nonneg hb.1]
        have := mul_le_mul_of_nonneg_right hb.2 (mul_nonneg hwS1 hK1); nlinarith
      have e2 : ((iS k:ℝ)+1)*((Pstar (nS k):ℝ)+1)*4^(Pstar (nS k))*
          (2*(facW (iS k)^2*(∑ i' ∈ range (iS k),∑ l ∈ range (Pstar (nS k)+1),descTestB ν (nS k) i' l (εS k)
          ((nS k:ℝ)*εS k^2) (testB (nS k)) (testCL c (HS k) (nS k)) (testp Cg (nS k)) 1 (Dχ/testB (nS k))
          (|(nS k:ℝ)*εS k| * raiseCost ν 1) 1 (saS k) 1 (κR*1*κR) μs ((nS k:ℝ)^((1:ℝ)/20)) Cl κ μ
          (2*((κR*1*κR)*(2*(1+1/μs))^3)) (mixedCost44 ν (testCL c (HS k) (nS k))) (1/ν) (UinS k) 0
          (testKr0 ν ℓ1 (testCL c (HS k) (nS k)) (nS k)) (scTest (nS k)))^2/2)+
          (nS k:ℝ)*εS k^2*(facW (iS k)*qk k (iS k))^2) ≤ 1 := by
        refine le_trans ?_ hg
        have hq2 : (nS k:ℝ)*εS k^2*(facW (iS k)*qk k (iS k))^2 ≤ facW (iS k)^2*(ℓ1*qk k (iS k)^2) := by
          rw [mul_pow]; have := mul_le_mul_of_nonneg_right hb.2 (mul_nonneg (sq_nonneg (facW (iS k)))
            (sq_nonneg (qk k (iS k)))); nlinarith
        have hc0 : (0:ℝ) ≤ ((iS k:ℝ)+1)*((Pstar (nS k):ℝ)+1)*4^(Pstar (nS k)) := by positivity
        have := mul_le_mul_of_nonneg_left hq2 hc0
        nlinarith
      rw [hA0d]; linear_combination 2*e1 + hk + e2
  have hb0C : Coarse nS (fun k => (nS k:ℝ)*εS k^2) :=
    coarse_of_bdd (nS:=nS) hn (C:=ℓ1) (Eventually.of_forall fun k => by rw [abs_of_nonneg (hb0 k).1]; exact hnε k)
  refine k8Small_sum_range' (fun k => mTest (nS k)+1) (fun k => Nat.succ_pos _) (A:=35) (by norm_num)
    (fun k => by push_cast; have := Nat.cast_nonneg (α:=ℝ) (cutDegree (nS k)); linarith [hm34 k]) _ fun iS hi => ?_
  have hi' : ∀ k,iS k ≤ mTest (nS k) := fun k => Nat.lt_succ_iff.1 (hi k)
  have t1 : K8Small nS (fun k => max (lastk k (iS k)) 0) :=
    (hLast iS hi').mono (Eventually.of_forall fun k => max_zero_abs_le le_rfl)
  have t2 : K8Small nS (fun k => (nS k:ℝ)*εS k^2*(((2*iS k+4:ℕ):ℝ)*(Bd'+Tst (nS k)^(-2:ℝ)))*
      (2:ℝ)^(-(Pstar (nS k):ℤ))) := by
    refine k8Small_polyExp_Pstar hn (a:=1) (by norm_num) ⟨Real.log (ℓ1*(Bd'+1)*72+1)+1,by
      have := Real.log_nonneg (by have : 0 ≤ ℓ1*(Bd'+1)*72 := by positivity
                                  linarith : (1:ℝ) ≤ ℓ1*(Bd'+1)*72+1); linarith,?_⟩
    refine Eventually.of_forall fun k => ?_
    set K := (cutDegree (nS k):ℝ)
    have hK : 0 ≤ K := Nat.cast_nonneg _
    have hT2 : Tst (nS k)^(-2:ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (hTst1 k) (by norm_num)
    have hT20 : 0 ≤ Tst (nS k)^(-2:ℝ) := Real.rpow_nonneg (by linarith [hTst1 k]) _
    have hj : ((2*iS k+4:ℕ):ℝ) ≤ 72*(1+K) := by
      have h1 : (iS k:ℝ) ≤ mTest (nS k) := by exact_mod_cast hi' k
      push_cast; linarith [hm34 k]
    have hb := hb0 k
    set A := ℓ1*(Bd'+1)*72
    have hA0 : 0 ≤ A := by positivity
    have e1 : |(nS k:ℝ)*εS k^2*(((2*iS k+4:ℕ):ℝ)*(Bd'+Tst (nS k)^(-2:ℝ)))| ≤ A*(1+K) := by
      rw [abs_of_nonneg (mul_nonneg hb.1 (mul_nonneg (Nat.cast_nonneg _) (by linarith)))]
      have : ((2*iS k+4:ℕ):ℝ)*(Bd'+Tst (nS k)^(-2:ℝ)) ≤ 72*(1+K)*(Bd'+1) :=
        mul_le_mul hj (by linarith) (by linarith) (by positivity)
      calc (nS k:ℝ)*εS k^2*(((2*iS k+4:ℕ):ℝ)*(Bd'+Tst (nS k)^(-2:ℝ))) ≤ ℓ1*(72*(1+K)*(Bd'+1)) :=
            mul_le_mul hb.2 this (mul_nonneg (Nat.cast_nonneg _) (by linarith)) hℓ
        _ = A*(1+K) := by simp only [A]; ring
    refine e1.trans ?_
    rw [pow_one]
    have hL := Real.add_one_le_exp (Real.log (A+1)*(1+K))
    have hL2 : Real.log (A+1) ≤ Real.log (A+1)*(1+K) := le_mul_of_one_le_right (Real.log_nonneg (by linarith)) (by linarith)
    have hE : A+1 ≤ Real.exp (Real.log (A+1)*(1+K)) := by
      rw [← Real.exp_log (by linarith : (0:ℝ) < A+1)] ; exact Real.exp_le_exp.2 (by rw [Real.log_exp]; exact hL2)
    have hE2 : 1+K ≤ Real.exp (1+K) := by linarith [Real.add_one_le_exp (1+K)]
    calc A*(1+K) ≤ (A+1)*(1+K) := by nlinarith
      _ ≤ Real.exp (Real.log (A+1)*(1+K))*Real.exp (1+K) := mul_le_mul hE hE2 (by linarith) (by positivity)
      _ = Real.exp ((Real.log (A+1)+1)*(1+K)) := by rw [← Real.exp_add]; ring_nf
  have t3 : K8Small nS (fun k => (nS k:ℝ)*εS k^2*(facW (iS k)*qk k (iS k))) :=
    Negl.k8Small hn (((hqN iS hi').mul_coarse hn (hb0C.mul hn (coarse_facW hn iS (Eventually.of_forall fun k => by
      have := hi' k; have := hmSt k; omega)))).mono (Eventually.of_forall fun k => le_of_eq (by ring_nf)))
  exact ((t1.add t2).add t3).mono (Eventually.of_forall fun k => le_of_eq (congrArg abs (by ring)))

set_option maxHeartbeats 16000000 in
/-- **The last insertion read on the test, along the sequence** (any functional `φ`). -/
theorem last_rd_seq0 {ν : ℝ} (p : 0<ν) (nS MS : ℕ → ℕ) [∀ k,NeZero (MS k)] (εS : ℕ → ℝ)
    (hn : Tendsto nS atTop atTop) {aM : ℝ} (haM : 0<aM) (hM : ∀ k,aM*(nS k:ℝ) ≤ MS k)
    (hε0 : ∀ k,0 ≤ εS k) (hs : ∀ k,3*εS k<ν^4) (hε : Tendsto εS atTop (𝓝 0)) {ℓ : ℝ}
    (hnε : Tendsto (fun k => (nS k:ℝ)*εS k^2) atTop (𝓝 ℓ))
    {C0 : ℝ} (hC0 : 0 ≤ C0) (hco : Coarse nS (fun k => Tst (nS k)^C0))
    (ι : ℕ → Type) [hι : ∀ k,Fintype (ι k)] (a τ : ∀ k,ι k → ℝ) (z : ∀ k,ι k → ℤ × ℤ)
    (hdat : ∀ᶠ k in atTop,TstarProps ν C0 (nS k) (a k) (τ k) (z k)) :
    ∃ L : ℕ → ℝ,K8Small nS L ∧ ∀ᶠ k in atTop,
      ∀ G : Ten (SlabCoord (Site (nS k) (MS k))) 2,SlotSymmetric G.ofLp → ‖G‖=1 →
      ∀ i ≤ mTest (nS k),∀ r ∈ Icc 0 (testB (nS k)),
      ∀ (φ : Ten (SlabCoord (Site (nS k) (MS k))) (2*i+4) →L[ℝ] ℝ) {cφ : ℝ},(∀ W,|φ W| ≤ cφ*‖W‖) → 0 ≤ cφ →
        (nS k:ℝ)*εS k^2*(facW i*|φ (grP (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k)) (Tst (nS k)^C0)
          (a k) (τ k) (z k) (2*i+4) (recSlab (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k))
            (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k))⁻¹ (εS k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0)
            (scTest (nS k)) (a k) (τ k) (z k) (testChi (testB (nS k)))
            ((((nS k:ℝ)*εS k) • riseL (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k))⁻¹ 1) G)
            i (Pstar (nS k)) r))|) ≤ cφ*L k := by
  classical
  -- the size of `nε^2`
  obtain ⟨ℓ1,hℓ1⟩ := hnε.bddAbove_range
  have hnε1 : ∀ k,(nS k:ℝ)*εS k^2 ≤ ℓ1 := fun k => hℓ1 ⟨k,rfl⟩
  have hℓ10 : 0 ≤ ℓ1 := (by positivity : (0:ℝ) ≤ (nS 0:ℝ)*εS 0^2).trans (hnε1 0)
  -- the decay of the position maximum
  obtain ⟨E0,c,hE0,hE0s,hc,hdec⟩ := slab_position_decay_q p (A:=1/aM) (by positivity)
  have hM' : ∀ k,(nS k:ℝ) ≤ (1/aM)*MS k := fun k => by
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ haM,mul_comm]; exact hM k
  -- the fixed inputs
  obtain ⟨Cg,hCg⟩ := gr_P_cost p C0 hC0
  obtain ⟨κi,τi,Qi,hκi,hτi,hQi,hins⟩ := ins_coarse p
  obtain ⟨Ac,hAc,hcper⟩ := cper_le p
  obtain ⟨Bd',hBd',hdT⟩ := dT_uniform p
  obtain ⟨μ,hμ,κ,hκ,Cl,hCl,hloc⟩ := flow_hloc p
  obtain ⟨Dχ,hDχ0,hDχ⟩ := chi0_deriv_bound
  obtain ⟨μs,hμs,κR,hκR,hroot⟩ := root_cloc p
  -- the scales of slab `k`
  set Bk : ℕ → ℝ := fun k => testB (nS k) with hBkd
  set mk : ℕ → ℕ := fun k => mTest (nS k) with hmkd
  set Pk : ℕ → ℕ := fun k => Pstar (nS k) with hPkd
  set Hk : ℕ → ℝ := fun k => Tst (nS k)^C0 with hHkd
  set b0k : ℕ → ℝ := fun k => (nS k:ℝ)*εS k^2 with hb0kd
  set TLk : ℕ → ℝ := fun k => ((mk k:ℝ)+2*Pk k+3)*(nS k*Bk k+2*Hk k) with hTLkd
  set CLk : ℕ → ℝ := fun k => Real.exp (c*(1+TLk k/nS k)) with hCLkd
  set C1 : ℝ := Real.exp (c*(1+1)) with hC1d
  set pk : ℕ → ℝ := fun k => Real.exp (max Cg 0*((2*mk k+5:ℕ):ℝ)*Real.log (2+Tst (nS k))) with hpkd
  set Xp : ℕ → ℝ := fun k => Dχ/Bk k with hXpd
  set Kr0k : ℕ → ℝ := fun k => (2*(mk k:ℝ)+4)*Real.sqrt (ℓ1*riseQ ν (CLk k)*Bk k) with hKr0d
  set S0bk : ℕ → ℝ := fun k => |(nS k:ℝ)*εS k| * raiseCost ν 1 with hS0bd
  set sak : ℕ → ℝ := fun k => ∑ i,|a k i| with hsakd
  set Lk1 : ℝ := 2*((κR*1*κR)*(2*(1+1/μs))^3) with hLk1d
  set Rdk : ℕ → ℝ := fun k => (nS k:ℝ)^((1:ℝ)/20) with hRdkd
  set Uin : ℕ → ℝ := fun k => ‖(hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k))⁻¹‖ with hUind
  -- one size for the recursion
  obtain ⟨YS,hYc,hYev⟩ : ∃ YS : ℕ → ℝ,Coarse nS YS ∧ ∀ᶠ j in atTop,∀ i ≤ mk j,∀ l ≤ Pk j,
      0 ≤ recF (nS j) ν (εS j) (coarseB (riseK (nS j) ν (εS j) (CLk j) (Bk j)) ((nS j:ℝ)*εS j^2*pk j*Bk j)
          (x00 (nS j) ν (εS j) (CLk j) (Bk j) 1 1)) (coarseB (riseK (nS j) ν (εS j) (CLk j) (Bk j))
          ((nS j:ℝ)*εS j^2*pk j*Bk j) (x00 (nS j) ν (εS j) (CLk j) (Bk j) (Xp j) 1)) (scTest (nS j))
          ((nS j:ℝ)*εS j^2) (pk j) 1 (S0bk j) i l ∧
      recF (nS j) ν (εS j) (coarseB (riseK (nS j) ν (εS j) (CLk j) (Bk j)) ((nS j:ℝ)*εS j^2*pk j*Bk j)
          (x00 (nS j) ν (εS j) (CLk j) (Bk j) 1 1)) (coarseB (riseK (nS j) ν (εS j) (CLk j) (Bk j))
          ((nS j:ℝ)*εS j^2*pk j*Bk j) (x00 (nS j) ν (εS j) (CLk j) (Bk j) (Xp j) 1)) (scTest (nS j))
          ((nS j:ℝ)*εS j^2) (pk j) 1 (S0bk j) i l ≤ YS j :=
    recF_test hn hℓ10 εS hε0 hnε1 (Cg:=Cg) hc hDχ0 Hk (fun k => Real.rpow_nonneg (by unfold Tst; positivity) _) hco
  set Fk : ℕ → ℝ := fun k => facW (mk k)*(((Pk k:ℝ)+1)*max (YS k) 0) with hFkd
  set qk : ℕ → ℕ → ℝ := fun k i => testRho ν (2*i+4) (nS k) (εS k) (sak k) (Hk k) Qi κi τi Bd' (Tst (nS k))
    (Fk k) 0 (cperB ν (nS k) (2*i+4) (εS k) Ac (Fk k)) with hqkd
  set lastk : ℕ → ℕ → ℝ := fun k i => lastInsB (b0k k) 2
    (lastSrcC (nS k) (b0k k) 1 (wS 1 (κR*1*κR) μs 1) (srcK1 ν C1) (srcK1 ν (CLk k)) (Xp k) 1 (Bk k) (nS k))
    (6*((2*i+4:ℕ):ℝ)*(∫ s in (0)..Ustar (nS k),kerG Lk1 (mixedCost44 ν C1) (Uin k) 1 s))
    (∑ i' ∈ range i,∑ l ∈ range (Pk k+1),descTestB ν (nS k) i' l (εS k) (b0k k) (Bk k) (CLk k) (pk k) 1 (Xp k)
      (S0bk k) 1 (sak k) 1 (κR*1*κR) μs (Rdk k) Cl κ μ Lk1 (mixedCost44 ν (CLk k)) (1/ν) (Uin k) 0 (Kr0k k)
      (scTest (nS k)))
    (((2*i+4:ℕ):ℝ)*(Bd'+Tst (nS k)^(-2:ℝ))) (qk k i) (Bk k) i (Pk k) with hlastkd
  set Lk8 : ℕ → ℝ := fun k => ∑ i ∈ range (mk k+1),(max (lastk k i) 0+
      b0k k*((((2*i+4:ℕ):ℝ)*(Bd'+Tst (nS k)^(-2:ℝ)))*(2:ℝ)^(-(Pk k:ℤ)))+b0k k*(facW i*qk k i)) with hLk8d
  have hL8 : K8Small nS Lk8 :=
    last_k8 hn p hℓ10 εS hε0 hnε1 (Cg:=Cg) hc hDχ0 hC0 Hk (fun k => Real.rpow_nonneg (by unfold Tst; positivity) _) hco
      sak (fun k => sum_nonneg fun _ _ => abs_nonneg _) (hdat.mono fun k hk => hk.2.2.1.trans (le_of_eq (by
        unfold Tst; rw [← Real.exp_mul,mul_comm]))) Uin
      (fun k => ⟨norm_nonneg _,hinv_norm p (hε0 k) (hs k)⟩) YS hYc hAc hμs hκR hQi hκi hτi hBd' hCl hκ hμ
      Fk (fun k => rfl) qk (fun k i => rfl) lastk (fun k i => rfl) |>.mono (Eventually.of_forall fun k =>
        le_of_eq (congrArg abs (sum_congr rfl fun i _ => by ring)))
  refine ⟨Lk8,hL8,?_⟩
  have e1 : ∀ᶠ k in atTop,1 ≤ nS k := hn.eventually (eventually_ge_atTop 1)
  have e4 : ∀ᶠ k in atTop,εS k ≤ E0 := hε.eventually (Iic_mem_nhds hE0)
  filter_upwards [e1,e4,hdat,hYev] with k h1 h4 hd hY
  intro G hG hG1 i hi r hr φ cφ hφ hcφ
  have hn0 : 0 < nS k := h1
  have hnr : (1:ℝ) ≤ nS k := by exact_mod_cast h1
  have hnr0 : (0:ℝ) < nS k := by linarith
  have hB1 : 1 ≤ Bk k := one_le_testB _
  have hB0 : 0 < Bk k := by linarith
  obtain ⟨h2T,happ,hsa',hτ',hρ1,hρ2⟩ := hd
  have hH : 0 ≤ Hk k := Real.rpow_nonneg (by linarith) _
  have hTL0 : 0 ≤ TLk k := by simp only [TLk]; positivity
  have decayL : ∀ u ∈ Icc (0:ℝ) (TLk k),positionMaximum (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k))
      (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k))⁻¹ u ≤ CLk k*(1+u)^(-((7:ℝ)/6)) := by
    intro u hu
    have := hdec (TLk k/nS k) (by positivity) (nS k) (MS k) (hM' k) (εS k) (hε0 k) h4 (hs k) u hu.1
      (by rw [div_mul_cancel₀ _ hnr0.ne']; exact hu.2)
    exact this
  have decay1 : ∀ u ∈ Icc (0:ℝ) (nS k),positionMaximum (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k))
      (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k))⁻¹ u ≤ C1*(1+u)^(-((7:ℝ)/6)) := by
    intro u hu
    exact hdec 1 zero_le_one (nS k) (MS k) (hM' k) (εS k) (hε0 k) h4 (hs k) u hu.1 (by rw [one_mul]; exact hu.2)
  -- the insertion bound
  have hlogT : 0 ≤ Real.log (2+Tst (nS k)) := Real.log_nonneg (by linarith)
  have hpk : ∀ i ≤ mk k,∀ v,‖grP (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k)) (Hk k) (a k) (τ k)
      (z k) (2*i+4) v‖ ≤ pk k*‖v‖ := by
    intro i hi v
    have hop := hCg (Tst (nS k)) h2T (a k) (τ k) (z k) (2*i+4) hsa' hτ' (nS k) (MS k) (hε0 k) (hs k)
    refine ((ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right (hop.trans ?_) (norm_nonneg _)))
    refine Real.exp_le_exp.2 ?_
    have hj : (((2*i+4:ℕ):ℝ)+1) ≤ ((2*mk k+5:ℕ):ℝ) := by
      have : 2*i+4+1 ≤ 2*mk k+5 := by omega
      exact_mod_cast this
    have hj0 : (0:ℝ) ≤ ((2*i+4:ℕ):ℝ)+1 := by positivity
    have hm0 : 0 ≤ max Cg 0 := le_max_right _ _
    calc Cg*(((2*i+4:ℕ):ℝ)+1)*Real.log (2+Tst (nS k)) ≤ max Cg 0*(((2*i+4:ℕ):ℝ)+1)*Real.log (2+Tst (nS k)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hj0) hlogT
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj hm0) hlogT
  have hp0 : 0 ≤ pk k := (Real.exp_pos _).le
  -- the cutoff
  have hX : ∀ u ∈ Icc 0 (Bk k),|testChi (Bk k) u| ≤ 1 := fun u _ => testChi_abs_le _ _
  have hX' : ∀ u ∈ Icc 0 (Bk k),|testChi' (Bk k) u| ≤ Xp k := fun u _ => testChi'_abs_le hB0 hDχ u
  have hL : 0 ≤ Xp k := div_nonneg hDχ0 hB0.le
  have hLip : ∀ r ∈ Icc 0 (Bk k),∀ u ∈ Icc 0 r,|testChi (Bk k) u-testChi (Bk k) r| ≤ Xp k*(r-u) :=
    fun r _ u hu => testChi_lip hB0 hDχ hu.2
  -- the slab scales
  have hUs : Ustar (nS k) ≤ nS k := Ustar_le_self hnr
  have hUB : Ustar (nS k) ≤ nS k*Bk k := hUs.trans (le_mul_of_one_le_right hnr0.le hB1)
  have hRd : 0 < Rdk k := Real.rpow_pos_of_pos hnr0 _
  have hCL : 0 < CLk k := Real.exp_pos _
  have hC1 : 0 < C1 := Real.exp_pos _
  have hrQ : 0 ≤ riseQ ν (CLk k) := by
    unfold riseQ
    have := (mixed_cost_pos (ν:=ν) hCL).le
    have h0 := physRowConst_nonneg ν
    exact mul_nonneg (by norm_num) (mul_nonneg (by positivity) (mul_nonneg (by norm_num) this))
  have hKr0 : 0 ≤ Kr0k k := mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  have hKr : ∀ i' ≤ mk k,riseK (nS k) ν (εS k) (CLk k) (Bk k) i' ≤ Kr0k k := by
    intro i' hi'
    refine (riseK_le hn0 hrQ hB0.le (hnε1 k) i').trans ?_
    have hi'' : (i':ℝ) ≤ mk k := by exact_mod_cast hi'
    have : (2*(i':ℝ)+4) ≤ 2*(mk k:ℝ)+4 := by linarith
    exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
  have hS0b : ‖(((nS k:ℝ)*εS k) • riseL (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k))⁻¹ 1) G‖ ≤
      S0bk k := by
    rw [ContinuousLinearMap.smul_apply,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((riseL_le p (hε0 k) (hs k) 1 G).trans (by rw [hG1,mul_one])) (abs_nonneg _)
  have hY0 : 0 ≤ max (YS k) 0 := le_max_right _ _
  have hF0 : 0 ≤ Fk k := mul_nonneg (facW_pos _).le (mul_nonneg (by positivity) hY0)
  have hF : ∀ i ≤ mk k,facW i*∑ l ∈ range (Pk k+1),recF (nS k) ν (εS k)
      (coarseB (riseK (nS k) ν (εS k) (CLk k) (Bk k)) (b0k k*pk k*Bk k) (x00 (nS k) ν (εS k) (CLk k) (Bk k) 1 ‖G‖))
      (coarseB (riseK (nS k) ν (εS k) (CLk k) (Bk k)) (b0k k*pk k*Bk k) (x00 (nS k) ν (εS k) (CLk k) (Bk k) (Xp k) ‖G‖))
      (scTest (nS k)) (b0k k) (pk k) 1 (S0bk k) i l ≤ Fk k := by
    intro i hi
    rw [hG1]
    have hs1 : ∑ l ∈ range (Pk k+1),recF (nS k) ν (εS k)
        (coarseB (riseK (nS k) ν (εS k) (CLk k) (Bk k)) (b0k k*pk k*Bk k) (x00 (nS k) ν (εS k) (CLk k) (Bk k) 1 1))
        (coarseB (riseK (nS k) ν (εS k) (CLk k) (Bk k)) (b0k k*pk k*Bk k) (x00 (nS k) ν (εS k) (CLk k) (Bk k) (Xp k) 1))
        (scTest (nS k)) (b0k k) (pk k) 1 (S0bk k) i l ≤ ((Pk k:ℝ)+1)*max (YS k) 0 := by
      calc _ ≤ ∑ l ∈ range (Pk k+1),max (YS k) 0 := sum_le_sum fun l hl =>
            (hY i hi l (Nat.lt_succ_iff.1 (mem_range.1 hl))).2.trans (le_max_left _ _)
        _ = _ := by simp
    have hs0 : 0 ≤ ∑ l ∈ range (Pk k+1),recF (nS k) ν (εS k)
        (coarseB (riseK (nS k) ν (εS k) (CLk k) (Bk k)) (b0k k*pk k*Bk k) (x00 (nS k) ν (εS k) (CLk k) (Bk k) 1 1))
        (coarseB (riseK (nS k) ν (εS k) (CLk k) (Bk k)) (b0k k*pk k*Bk k) (x00 (nS k) ν (εS k) (CLk k) (Bk k) (Xp k) 1))
        (scTest (nS k)) (b0k k) (pk k) 1 (S0bk k) i l :=
      sum_nonneg fun l hl => (hY i hi l (Nat.lt_succ_iff.1 (mem_range.1 hl))).1
    calc _ ≤ facW (mk k)*∑ l ∈ range (Pk k+1),recF (nS k) ν (εS k)
          (coarseB (riseK (nS k) ν (εS k) (CLk k) (Bk k)) (b0k k*pk k*Bk k) (x00 (nS k) ν (εS k) (CLk k) (Bk k) 1 1))
          (coarseB (riseK (nS k) ν (εS k) (CLk k) (Bk k)) (b0k k*pk k*Bk k) (x00 (nS k) ν (εS k) (CLk k) (Bk k) (Xp k) 1))
          (scTest (nS k)) (b0k k) (pk k) 1 (S0bk k) i l := mul_le_mul_of_nonneg_right (facW_mono hi) hs0
      _ ≤ _ := mul_le_mul_of_nonneg_left hs1 (facW_pos _).le
  have hΨ := (hroot (nS k) (MS k) (hε0 k) (hs k)).1
  have hΦ := (hroot (nS k) (MS k) (hε0 k) (hs k)).2.1
  have hTst0 : 0 ≤ Tst (nS k) := by unfold Tst; positivity
  have hl0 : ∀ i',0 ≤ max (lastk k i') 0 := fun i' => le_max_right _ _
  have hη00 : 0 ≤ ∑ i' ∈ range (mk k+1),max (lastk k i') 0 := sum_nonneg fun i' _ => hl0 i'
  have hη4 : ∀ i' ≤ mk k,lastk k i' ≤ ∑ i' ∈ range (mk k+1),max (lastk k i') 0 := fun i' hi' =>
    (le_max_left _ _).trans (single_le_sum (f:=fun i' => max (lastk k i') 0) (fun i' _ => hl0 i')
      (mem_range.2 (Nat.lt_succ_of_le hi')))
  have key := last_rd_slab p (hε0 k) (hs k) hn0 (Sum.inl (0,0)) (Hk k) (scTest (nS k)) (a k) (τ k) (z k)
    (testChi_hasDerivAt (Bk k)) (testChi'_cont (Bk k)) (testChi_zero (Bk k)) G hG (mk k) (Pk k)
    (b0:=b0k k) (C1:=C1) (N1:=nS k) (Tst1:=nS k) (C:=CLk k) (B:=Bk k) (p:=pk k) (Xχ:=1)
    (Xχ':=Xp k) (Lχ:=Xp k) (Tst:=TLk k) (Rd:=Rdk k) (F:=Fk k) (S0b:=S0bk k) (Tw:=Tst (nS k))
    (η0:=∑ i' ∈ range (mk k+1),max (lastk k i') 0)
    rfl hH hτ' (scTest_nonneg _) hC1 hnr0.le hCL hp0 hpk hB0.le hX hX' hL hLip le_rfl decayL le_rfl decay1
    hUB hUs hRd hCl hμ hκ (hloc (nS k) (MS k) (hε0 k) (hs k)) hμs hκR hΨ hΦ hKr0 hKr hS0b hF
    hBd' hQi hκi hτi hTst0 hAc
    (fun R' j δ hδ Z F' hZ => hins (nS k) (MS k) (hε0 k) (hs k) hn0 hTst0 (a k) (τ k) (z k) happ hρ1 hρ2
      (hdT _ hTst0) hH hτ' R' j hδ Z hZ)
    (fun Z F' δ hδ hZ => hcper (nS k) (MS k) hn0 (hε0 k) (hs k) Z hδ hZ)
    (by intro i' hi'; rw [hG1,srcK_one hG1,srcK_one hG1]; exact hη4 i' hi') hη00 i hi r hr φ hφ hcφ
  refine key.trans (mul_le_mul_of_nonneg_left ?_ hcφ)
  have hq0 : ∀ i',0 ≤ qk k i' := fun i' => by
    simp only [qk]; unfold testRho
    have hrS : 0 ≤ rootShiftC ν (εS k) := by unfold rootShiftC; have := hε0 k; positivity
    exact rhoB_nonneg (sum_nonneg fun _ _ => abs_nonneg _) hrS hQi hH hF0 (Real.sqrt_nonneg _) hBd' hTst0
      (cperB_nonneg p (hε0 k) hAc hF0) (Nat.cast_nonneg _)
  have hb00 : 0 ≤ b0k k := by simp only [b0k]; positivity
  have ht : ∀ i',0 ≤ b0k k*((((2*i'+4:ℕ):ℝ)*(Bd'+Tst (nS k)^(-2:ℝ)))*(2:ℝ)^(-(Pk k:ℤ)))+b0k k*(facW i'*qk k i') :=
    fun i' => add_nonneg (mul_nonneg hb00 (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg hBd' (Real.rpow_nonneg hTst0 _))) (by positivity)))
      (mul_nonneg hb00 (mul_nonneg (facW_pos _).le (hq0 i')))
  have hs1 := single_le_sum (f:=fun i' => b0k k*((((2*i'+4:ℕ):ℝ)*(Bd'+Tst (nS k)^(-2:ℝ)))*(2:ℝ)^(-(Pk k:ℤ)))+
    b0k k*(facW i'*qk k i')) (fun i' _ => ht i') (mem_range.2 (Nat.lt_succ_of_le hi))
  have e : Lk8 k=∑ i' ∈ range (mk k+1),max (lastk k i') 0+∑ i' ∈ range (mk k+1),
      (b0k k*((((2*i'+4:ℕ):ℝ)*(Bd'+Tst (nS k)^(-2:ℝ)))*(2:ℝ)^(-(Pk k:ℤ)))+b0k k*(facW i'*qk k i')) := by
    simp only [Lk8,← sum_add_distrib]; exact sum_congr rfl fun i' _ => by ring
  rw [e]
  have := hs1
  simp only at this ⊢
  linarith

/-- **B2 of `grade_trial`: the last insertion read on the test grade is `e^{-ck}`-small.**
Along the test sequence, `|b_0(2i+4)!|\,|⟨h_{i+1},E\,𝒫_{2i+4}Z_{i,P_*}(r)⟩|\le e_2‖x‖_-`, `ExpSmall e_2`,
for every level `i\le m_{\rm test}` (the top level included). -/
theorem last_rd_seq (nS MS : ℕ → ℕ) [∀ k,NeZero (MS k)] (εS : ℕ → ℝ)
    (hn : Tendsto nS atTop atTop) {aM : ℝ} (haM : 0<aM) (hM : ∀ k,aM*(nS k:ℝ) ≤ MS k)
    (hε0 : ∀ k,0 ≤ εS k) (hs : ∀ k,3*εS k<(1:ℝ)^4) (hε : Tendsto εS atTop (𝓝 0)) {ℓ : ℝ} (_hℓ : 0<ℓ)
    (hnε : Tendsto (fun k => (nS k:ℝ)*εS k^2) atTop (𝓝 ℓ))
    {C0 : ℝ} (hC0 : 0 ≤ C0) (hco : Coarse nS (fun k => Tst (nS k)^C0))
    (ι : ℕ → Type) [hι : ∀ k,Fintype (ι k)] (a τ : ∀ k,ι k → ℝ) (z : ∀ k,ι k → ℤ × ℤ)
    (hdat : ∀ᶠ k in atTop,TstarProps 1 C0 (nS k) (a k) (τ k) (z k)) {c : ℝ} (hc : 0 ≤ c) :
    ∃ e2 : ℕ → ℝ,ExpSmall nS e2 ∧ ∀ᶠ k in atTop,
      ∀ C : Matrix (SlabCoord (Site (nS k) (MS k))) (SlabCoord (Site (nS k) (MS k))) ℝ,
      SlotSymmetric (matSlot C) → ‖(WithLp.toLp 2 (matSlot C) : Ten (SlabCoord (Site (nS k) (MS k))) 2)‖=1 →
      ∀ i ≤ mTest (nS k),∀ r ∈ Icc 0 (testB (nS k)),
      ∀ {ρ : ℝ} {O : symmetricTensors (SlabCoord (Site (nS k) (MS k))) (2*(i+1)+1+1) →ₗ[ℂ] (Phase (nS k) (MS k) → ℂ)}
        {E : symmetricTensors (SlabCoord (Site (nS k) (MS k))) (2*(i+1)+1+1) ≃ₗ[ℂ]
          symmetricTensors (SlabCoord (Site (nS k) (MS k))) (2*(i+1)+1+1)} {Q},
      DiagonalGradeEstimate (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k)) 1 1 (εS k) ρ O E Q →
      0 ≤ εS k*ρ → εS k*ρ ≤ 1/2 →
      ∀ (x : gibbsPolynomialSpace (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (2*(mStar (nS k)+1)))
        (h : ∀ j,SlotArray (SlabCoord (Site (nS k) (MS k))) (2*j+2)) (_ : ∀ j,SlotSymmetric (h j))
        (_ : ∀ j (hj : j ≤ mStar (nS k)),
          (slotObservable one_pos zero_le_one (hε0 k) (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k))
            (h j)).val=((grV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)) ⟨j+1,by omega⟩ x :
              gibbsPolynomialSpace (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (2*(mStar (nS k)+1))) :
                MeasureTheory.Lp ℝ 2 (gibbs (nS k) (MS k) 1 1 (εS k)))),
      |(nS k:ℝ)*εS k^2*(((2*(i+1)+2).factorial:ℝ))| *
        |testF E (h (i+1)) (grP (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k)) (Tst (nS k)^C0)
            (a k) (τ k) (z k) (2*i+4)
            (recSlab (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k))
              (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k))⁻¹ (εS k) ((nS k:ℝ)*εS k^2)
              (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k) (z k) (testChi (testB (nS k)))
              (src0Tr (hε0 k) (hs k) C) i (Pstar (nS k)) r))| ≤
        e2 k*‖lamInvV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)) c x‖ := by
  obtain ⟨L,hL,hev⟩ := last_rd_seq0 one_pos nS MS εS hn haM hM hε0 hs hε hnε hC0 hco ι a τ z hdat
  have hL' : K8Small nS (fun k => max (L k) 0) := hL.mono (Eventually.of_forall fun k => max_zero_abs_le le_rfl)
  have hg : ∀ᶠ k in atTop,|Real.exp (c*((mTest (nS k):ℝ)+2))| ≤
      Real.exp ((70*c)*((cutDegree (nS k):ℝ)^8+1)) := Eventually.of_forall fun k => by
    rw [abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.2 ?_
    have hK : 0 ≤ (cutDegree (nS k):ℝ) := Nat.cast_nonneg _
    have hm := mTest_lin (nS k)
    have hK8 : (cutDegree (nS k):ℝ) ≤ (cutDegree (nS k):ℝ)^8+1 := by
      rcases le_or_gt 1 (cutDegree (nS k):ℝ) with h1 | h1
      · have : (cutDegree (nS k):ℝ) ≤ (cutDegree (nS k):ℝ)^8 := by
          calc (cutDegree (nS k):ℝ) = (cutDegree (nS k):ℝ)^1 := (pow_one _).symm
            _ ≤ _ := pow_le_pow_right₀ h1 (by norm_num)
        linarith
      · have := pow_nonneg hK 8; linarith
    have : (mTest (nS k):ℝ)+2 ≤ 70*((cutDegree (nS k):ℝ)^8+1) := by
      have := pow_nonneg hK 8; linarith
    have := mul_le_mul_of_nonneg_left this hc
    linarith
  refine ⟨fun k => (3/2*Real.sqrt 2)*(Real.exp (c*((mTest (nS k):ℝ)+2))*max (L k) 0),
    ((hL'.mul_exp (by positivity) hg).const_mul (3/2*Real.sqrt 2)).expSmall,?_⟩
  filter_upwards [hev] with k hk
  intro C hCs hC1 i hi r hr ρ O E Q hD hερ0 hερ x h hh exc
  have him : i+1 ≤ mStar (nS k) := by have := mTest_le (nS k); omega
  have hφ := fun W => testF_le hερ0 hD (h (i+1)) W
  have hcφ0 : 0 ≤ Real.sqrt (∑ t,h (i+1) t^2)*(1+εS k*ρ) := mul_nonneg (Real.sqrt_nonneg _) (by linarith)
  have key := hk (WithLp.toLp 2 (matSlot C)) hCs hC1 i hi r hr (testF E (h (i+1))) hφ hcφ0
  set Lx := ‖lamInvV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)) c x‖ with hLx
  have hLx0 : 0 ≤ Lx := norm_nonneg _
  have hcoef : facW i*Real.sqrt (∑ t,h (i+1) t^2) ≤
      Real.sqrt 2*‖grV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)) ⟨i+1+1,by omega⟩ x‖ := by
    have := test_coef_le (hε0 k) hD hερ (hh (i+1))
      (N:=‖grV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)) ⟨i+1+1,by omega⟩ x‖)
      (le_of_eq (by rw [exc (i+1) him]; try rfl))
    have e : Real.sqrt ((2*(i+1)+2).factorial:ℝ)=facW i := by
      unfold facW; rw [show 2*(i+1)+2=2*i+4 by ring]
    rwa [e] at this
  have hNL : ‖grV (n:=nS k) (M:=MS k) one_pos zero_le_one (hε0 k) (mStar (nS k)) ⟨i+1+1,by omega⟩ x‖ ≤
      Real.exp (c*((i+1+1:ℕ):ℝ))*Lx :=
    grV_le_lamI one_pos zero_le_one (hε0 k) (mStar (nS k)) c ⟨i+1+1,by omega⟩ x
  have hE2 : Real.exp (c*((i+1+1:ℕ):ℝ)) ≤ Real.exp (c*((mTest (nS k):ℝ)+2)) := by
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hc)
    have : (i:ℝ) ≤ mTest (nS k) := by exact_mod_cast hi
    push_cast; linarith
  have hfs : ((2*(i+1)+2).factorial:ℝ)=facW i*facW i := by
    rw [← sq,facW_sq,show 2*(i+1)+2=2*i+4 by ring]
  have hb0 : 0 ≤ (nS k:ℝ)*εS k^2 := by have := hε0 k; positivity
  have hfw := (facW_pos i).le
  set φv := |testF E (h (i+1)) (grP (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k)) (Tst (nS k)^C0)
            (a k) (τ k) (z k) (2*i+4)
            (recSlab (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k))
              (hartreeEnergyRoot (nS k) (MS k) one_pos zero_le_one (hε0 k) (hs k))⁻¹ (εS k) ((nS k:ℝ)*εS k^2)
              (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k) (z k) (testChi (testB (nS k)))
              (src0Tr (hε0 k) (hs k) C) i (Pstar (nS k)) r))| with hφv
  have key' : (nS k:ℝ)*εS k^2*(facW i*φv) ≤ Real.sqrt (∑ t,h (i+1) t^2)*(1+εS k*ρ)*max (L k) 0 :=
    key.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hcφ0)
  have hA : facW i*Real.sqrt (∑ t,h (i+1) t^2) ≤ Real.sqrt 2*(Real.exp (c*((mTest (nS k):ℝ)+2))*Lx) :=
    hcoef.trans (mul_le_mul_of_nonneg_left (hNL.trans (mul_le_mul_of_nonneg_right hE2 hLx0)) (Real.sqrt_nonneg _))
  have hM0 : 0 ≤ max (L k) 0 := le_max_right _ _
  rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ (nS k:ℝ)*εS k^2*(((2*(i+1)+2).factorial:ℝ))),hfs]
  calc (nS k:ℝ)*εS k^2*(facW i*facW i)*φv = facW i*((nS k:ℝ)*εS k^2*(facW i*φv)) := by ring
    _ ≤ facW i*(Real.sqrt (∑ t,h (i+1) t^2)*(1+εS k*ρ)*max (L k) 0) := mul_le_mul_of_nonneg_left key' hfw
    _ = (facW i*Real.sqrt (∑ t,h (i+1) t^2))*(1+εS k*ρ)*max (L k) 0 := by ring
    _ ≤ (Real.sqrt 2*(Real.exp (c*((mTest (nS k):ℝ)+2))*Lx))*(3/2)*max (L k) 0 :=
        mul_le_mul_of_nonneg_right (mul_le_mul hA (by linarith) (by linarith)
          (by have := Real.sqrt_nonneg 2; positivity)) hM0
    _ = _ := by ring

end
end SlabHeat3D
