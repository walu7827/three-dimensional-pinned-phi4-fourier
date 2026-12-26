import SlabHeat3D.M4RetEps
import SlabHeat3D.M4TestLastIns
import SlabHeat3D.M4DescTest
import SlabHeat3D.M4SrcEta2
import SlabHeat3D.M4RetPlain
import SlabHeat3D.M4KerDecay

/-!
# M4: the last insertion of the test on one slab, with all inputs discharged

`test_last_ins` at level `i` (with `m=i`) asks for three inputs along the plain (unweighted)
recursion; here they are discharged on one slab:
* the source work `⟨\hat Z_{0,0},w_0χS_0⟩\le c_1` is `src_work_S2` with `P=0` and the weight `1`:
  `c_1=lastSrcC`, whose constant in front of `χ^2` is the fixed-window `srcK ν C_1 G`;
* the plain descent `‖nε𝖣^↓Z_{i'+1,l}+b_0GZ_{i',l}‖\le E` is `desc_test_pt` with the weights
  `S_s=S_l=1` (`E` the sum of the `descTestB` over `i'<i`, `l\le P`), and
  `G=∫_0^{U_*}\mathrm{retG}(1)` has `‖G‖\le γ=6j∫_0^{U_*}g` (`retG_one_int`, `ker_decay_S`,
  `‖Φ(t)‖\le1`);
* the insertion bound `‖𝒫Z_{i',l}‖\le p‖Z_{i',l}‖+q` along the recursion is a hypothesis
  (`ins_coarse`).
The result is the bound `lastInsB` of the input `hη4` of `test_energy2` (`last_ins_slab`).
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor EulerSum Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The source constant of the last insertion (`hsrc` of `test_last_ins`). -/
def lastSrcC (n : ℕ) (b0 G w K1 K L Cχ B N1 : ℝ) : ℝ :=
  2*G*(abs b0*(w*K1)*13)*Cχ^2+srcTailB n b0 G w K1 K L Cχ B N1/2

/-- The numerator `a'` of the bound of `slab_coarse_Y`. -/
def lastInsA (b0 c1 E q : ℝ) (i P : ℕ) : ℝ :=
  2*c1+((i+1)*(P+1)*4^P)*(2*(facW i^2*E^2/2)+b0*(facW i*q)^2)

/-- The rate `b'` of the bound of `slab_coarse_Y`. -/
def lastInsRate (b0 γ p : ℝ) : ℝ := 2*(b0*γ+1/2)+5*(b0*p)+b0+1

/-- The bound of `test_last_ins`. -/
def lastInsB (b0 σ c1 γ E p q B : ℝ) (i P : ℕ) : ℝ :=
  4*b0*σ^(2*i+4)*(p*((2:ℝ)^(-(P:ℤ))*(lastInsA b0 c1 E q i P/lastInsRate b0 γ p*(Real.exp (lastInsRate b0 γ p*B)-1)))+
    Real.sqrt (lastInsA b0 c1 E q i P/lastInsRate b0 γ p*(Real.exp (lastInsRate b0 γ p*B)-1))*(facW i*q))

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs
local notation "D" => energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs)

theorem kerG_mono_a {L mc a a' σ : ℝ} (hL : 0 ≤ L) (hmc : 0 ≤ mc) (ha : 0 ≤ a) (h : a ≤ a') (t : ℝ) :
    kerG L mc a σ t ≤ kerG L mc a' σ t := by
  unfold kerG
  have : a^4 ≤ a'^4 := pow_le_pow_left₀ ha h 4
  have : 0 ≤ L*(mc*(1+|t|)^(-((14:ℝ)/13))) := by positivity
  gcongr

include hν hε hs in
set_option maxHeartbeats 4000000 in
/-- **The last insertion of the test on one slab.** -/
theorem last_ins_slab (hn : 0<n) (dd : J) (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ)
    (z : ι → ℤ × ℤ) {χ χ' : ℝ → ℝ} (hχd : ∀ r,HasDerivAt χ (χ' r) r) (hχ' : Continuous χ') (hχ0 : χ 0=0)
    (G : Ten J 2) (hG : SlotSymmetric G.ofLp) (i P : ℕ)
    {C1 N1 Tst1 C B pg p q Xχ Xχ' Lχ Tst Rd Cl κ μ μs κR Kr0 σ : ℝ}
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
    (hKr0 : 0 ≤ Kr0) (hKr : ∀ i' ≤ i,riseK n ν ε C B i' ≤ Kr0) (hσ : 0 ≤ σ)
    (hPq : ∀ r ∈ Icc 0 B,∀ i' ≤ i,∀ l ≤ P,
      ‖grP U H a τ z (2*i'+4) (recSlab U U⁻¹ ε b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL U⁻¹ 1) G) i' l r)‖ ≤
        p*‖recSlab U U⁻¹ ε b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL U⁻¹ 1) G) i' l r‖+q) :
    ∀ r ∈ Icc 0 B,∀ W : Matrix J J ℝ,‖W‖ ≤ σ →
      |2*b0*inner ℝ (prodOp (fun _ => facC i • W) (slabSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL U⁻¹ 1) G) P i r))
        (slabPc U H a τ z i (recSlab U U⁻¹ ε b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL U⁻¹ 1) G) i P r))| ≤
      lastInsB b0 σ
        (lastSrcC n b0 ‖G‖ (wS 1 (κR*1*κR) μs 1) (srcK ν C1 G) (srcK ν C G) Lχ Xχ B N1)
        (6*((2*i+4:ℕ):ℝ)*(∫ s in (0)..Ustar n,kerG (2*((κR*1*κR)*(2*(1+1/μs))^3)) (mixedCost44 ν C1) ‖(U)⁻¹‖ 1 s))
        (∑ i' ∈ range i,∑ l ∈ range (P+1),descTestB ν n i' l ε b0 B C pg Xχ Xχ' ‖(((n:ℝ)*ε) • riseL U⁻¹ 1) G‖
          ‖G‖ (∑ ν',|a ν'|) 1 (κR*1*κR) μs Rd Cl κ μ (2*((κR*1*κR)*(2*(1+1/μs))^3)) (mixedCost44 ν C) (1/ν)
          ‖(U)⁻¹‖ 0 Kr0 sc)
        p q B i P := by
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
  have hmain := test_last_ins hν hε hs hn b0 H sc a τ z χ hχc S0 i P (B:=B) (c1:=c1) (γ:=γ) (E:=Ed) (p:=p)
    (q:=q) (σ:=σ) hb00 hsc hγ0 hp hq hc10 hB hsrc hE (fun r hr i' hi' l hl => hPq r hr i' hi' l hl)
  intro r hr W hW
  exact hmain r hr i le_rfl W hW

end
end SlabHeat3D
