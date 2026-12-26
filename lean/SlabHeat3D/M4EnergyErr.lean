import SlabHeat3D.M4EnergyDesc
import SlabHeat3D.M4TestEnergy3
import SlabHeat3D.M4ExpSmallSum
import SlabHeat3D.M4LastInsSeq
import SlabHeat3D.M4EndNegl
import SlabHeat3D.M4Eta1
import SlabHeat3D.M4TestRemNegl
import SlabHeat3D.M4RhoNegl
import SlabHeat3D.M4SrcEta
import SlabHeat3D.M4SrcEta2
import SlabHeat3D.M4SrcNegl
import SlabHeat3D.M4MonoAux
import SlabHeat3D.M4LayerNegl
import SlabHeat3D.M4KerTail

/-!
# M4: the errors of the test are `e^{-ck}`-small along the sequence

`test_eta_small`: the error `η=((2(m+1)+1)η_0)T_0+(end)` of `test_energy3`, with
`η_0=\sum_{i<m}(η_1)_+ +\sum_{i\le m}((R_1)_++(\mathrm{last})_+)+(\mathrm{src})_+`, is `ExpSmall`
along the sequence. Each piece is negligible or `e^{-ck}`-small uniformly in the level
(`negl_testRem`, `negl_eta1` with `negl_desc_sums`, `expSmall_lastInsB`, `negl_srcRemB`,
`negl_srcTail`, `negl_endErrB`), and the level sums have `O(k)` terms (`expSmall_sum_range`).
-/

namespace SlabHeat3D
open Filter Topology Finset EulerSum Set
noncomputable section

/-- `srcK` at `‖G‖=1`. -/
def srcK1 (ν C : ℝ) : ℝ :=
  (((1+3).factorial:ℝ)/((1+1).factorial:ℝ))*(((1:ℕ):ℝ)+1)^2*(√(physRowConst ν)*(√(physRowConst ν^3)*EulerSum.mixedCost44 ν C*1))

theorem srcK_one {n M : ℕ} [NeZero M] {ν C : ℝ} {G : Tensor.Ten (SlabCoord (Site n M)) 2} (hG : ‖G‖=1) :
    srcK ν C G=srcK1 ν C := by
  unfold srcK srcK1; rw [hG]

theorem srcK1_nonneg (ν : ℝ) {C : ℝ} (hC : 0<C) : 0 ≤ srcK1 ν C := by
  unfold srcK1; have := (mixed_cost_pos (ν:=ν) hC).le; have := physRowConst_nonneg ν; positivity

theorem max_zero_abs_le {x y : ℝ} (h : x ≤ y) : |max x 0| ≤ |y| := by
  rw [abs_of_nonneg (le_max_right _ _)]; exact max_le (h.trans (le_abs_self _)) (abs_nonneg _)

variable {nS : ℕ → ℕ}

theorem coarse_srcK1 (hn : Tendsto nS atTop atTop) (ν : ℝ) {CS : ℕ → ℝ} (hC0 : ∀ j,0<CS j) (hC : Coarse nS CS) :
    Coarse nS (fun j => srcK1 ν (CS j)) :=
  ((Coarse.const hn ((((1+3).factorial:ℝ)/((1+1).factorial:ℝ))*(((1:ℕ):ℝ)+1)^2*
    (√(physRowConst ν)*√(physRowConst ν^3)))).mul hn (coarse_mixed hn ν hC0 hC)).mono
    (Eventually.of_forall fun j => le_of_eq (by unfold srcK1; ring_nf))

set_option maxHeartbeats 16000000 in
/-- **The errors of the test are `e^{-ck}`-small along the sequence.** -/
theorem test_eta_small (hn : Tendsto nS atTop atTop) {ν : ℝ} (p : 0<ν) {ℓ1 : ℝ} (hℓ : 0 ≤ ℓ1) (εS : ℕ → ℝ)
    (hε0 : ∀ k,0 ≤ εS k) (hnε : ∀ k,(nS k:ℝ)*εS k^2 ≤ ℓ1) {c Cg Dχ C0 : ℝ} (hc : 0 ≤ c) (hDχ : 0 ≤ Dχ)
    (hC0 : 0 ≤ C0) (HS : ℕ → ℝ) (hH0 : ∀ k,0 ≤ HS k) (hH : Coarse nS HS)
    (saS : ℕ → ℝ) (hsa0 : ∀ k,0 ≤ saS k) (hsa : ∀ᶠ k in atTop,saS k ≤ Real.exp (C0*((cutDegree (nS k):ℝ)*cutU (nS k))))
    (UinS : ℕ → ℝ) (hU : ∀ k,0 ≤ UinS k ∧ UinS k ≤ 1/ν) (YS : ℕ → ℝ) (hY : Coarse nS YS)
    {τw Kw δw Cf D0w κe KC KX sa Hh Bd κg τg Qg Bd1 κ1 τ1 Q1 κ2 τ2 Q2 T Ac : ℝ}
    (hτw : 0 ≤ τw) (hKw : 0 ≤ Kw) (hδw : 0<δw) (hCf : 0 ≤ Cf) (hD0w : 0 ≤ D0w) (hκe : 0 ≤ κe)
    (hKC : 0 ≤ KC) (hKX : 0 ≤ KX) (hsa' : 0 ≤ sa) (hHh : 0 ≤ Hh) (hBd : 0 ≤ Bd) (hQg : 0 ≤ Qg) (hκg : 0 ≤ κg)
    (hτg : 0<τg) (hBd1 : 0 ≤ Bd1) (hQ1 : 0 ≤ Q1) (hκ1 : 0 ≤ κ1) (hτ1 : 0<τ1) (hQ2 : 0 ≤ Q2) (hκ2 : 0 ≤ κ2)
    (hτ2 : 0<τ2) (hT : 1 ≤ T) (hAc : 0 ≤ Ac)
    {KW cA ξl Kend Lk μs κR κS cd T0 Qi κi τi Bd' Cl κ μ : ℝ} (hKW : 0 ≤ KW) (hcA : 0 ≤ cA) (hKend : 0 ≤ Kend)
    (hLk : 0 ≤ Lk) (hμs : 0<μs) (hκR : 0 ≤ κR) (hκS : 0 ≤ κS) (hcd : 0 ≤ cd) (hT0 : 0 ≤ T0) (hQi : 0 ≤ Qi)
    (hκi : 0 ≤ κi) (hτi : 0<τi) (hBd' : 0 ≤ Bd') (hCl : 0 ≤ Cl) (hκ : 0 ≤ κ) (hμ : 0<μ)
    (Fk : ℕ → ℝ) (hFk : ∀ k,Fk k=facW (mTest (nS k))*(((Pstar (nS k):ℝ)+1)*max (YS k) 0))
    (R1k : ℕ → ℕ → ℝ) (hR1k : ∀ k i,R1k k i=testRem ν i (nS k) (εS k) τw Kw δw Cf D0w ((nS k:ℝ)*εS k^2) κe KC KX sa Hh Bd
      κg τg Qg Bd1 κ1 τ1 Q1 κ2 τ2 Q2 T (saS k) (HS k) (Tst (nS k)) (Fk k) (Fk k/Real.sqrt (nS k))
      (cperB ν (nS k) (2*i+4) (εS k) Ac (Fk k)))
    (eta1k : ℕ → ℕ → ℝ) (heta1k : ∀ k i,eta1k k i=eta1B ν i (nS k) (εS k) (R1k k i) (KW/nS k) (UinS k) 2 cA ((nS k:ℝ)*εS k^2)
      (Ustar (nS k)) (ξl/4) (κe/nS k) (Fk k)
      (∑ l ∈ range (Pstar (nS k)+1),descTestB ν (nS k) i l (εS k) ((nS k:ℝ)*εS k^2) (testB (nS k)) (testCL c (HS k) (nS k)) (testp Cg (nS k)) 1 (Dχ/testB (nS k)) (|(nS k:ℝ)*εS k| * raiseCost ν 1) 1
        (saS k) 2 (κR*κS*κR) μs ((nS k:ℝ)^((1:ℝ)/20)) Cl κ μ Lk (mixedCost44 ν (Real.exp (cd*(1+testB (nS k))))) (1/ν) (UinS k)
        (KW/nS k) (testKr0 ν ℓ1 (testCL c (HS k) (nS k)) (nS k)) (scTest (nS k))))
    (qk : ℕ → ℕ → ℝ) (hqk : ∀ k i,qk k i=testRho ν (2*i+4) (nS k) (εS k) (saS k) (HS k) Qi κi τi Bd' (Tst (nS k))
      (Fk k) 0 (cperB ν (nS k) (2*i+4) (εS k) Ac (Fk k)))
    (lastk : ℕ → ℕ → ℝ) (hlastk : ∀ k i,lastk k i=lastInsB ((nS k:ℝ)*εS k^2) 2
      (lastSrcC (nS k) ((nS k:ℝ)*εS k^2) 1 (wS 1 (κR*1*κR) μs 1) (srcK1 ν (Real.exp (c*(1+1)))) (srcK1 ν (testCL c (HS k) (nS k))) (Dχ/testB (nS k)) 1 (testB (nS k)) (nS k))
      (6*((2*i+4:ℕ):ℝ)*(∫ s in (0)..Ustar (nS k),kerG (2*((κR*1*κR)*(2*(1+1/μs))^3)) (mixedCost44 ν (Real.exp (c*(1+1)))) (UinS k) 1 s))
      (∑ i' ∈ range i,∑ l ∈ range (Pstar (nS k)+1),descTestB ν (nS k) i' l (εS k) ((nS k:ℝ)*εS k^2) (testB (nS k)) (testCL c (HS k) (nS k)) (testp Cg (nS k)) 1 (Dχ/testB (nS k))
        (|(nS k:ℝ)*εS k| * raiseCost ν 1) 1 (saS k) 1 (κR*1*κR) μs ((nS k:ℝ)^((1:ℝ)/20)) Cl κ μ (2*((κR*1*κR)*(2*(1+1/μs))^3)) (mixedCost44 ν (testCL c (HS k) (nS k))) (1/ν) (UinS k) 0 (testKr0 ν ℓ1 (testCL c (HS k) (nS k)) (nS k))
        (scTest (nS k)))
      (((2*i+4:ℕ):ℝ)*(Bd'+Tst (nS k)^(-2:ℝ))) (qk k i) (testB (nS k)) i (Pstar (nS k)))
    (srck : ℕ → ℝ) (hsrck : ∀ k,srck k=srcEtaB (nS k) ((nS k:ℝ)*εS k^2) 1 (wS 2 (κR*κS*κR) μs 1) (srcK1 ν (testCL c (HS k) (nS k))) (Dχ/testB (nS k)) 1 (testB (nS k))
        (∑ m ∈ range (Pstar (nS k)),(((1+3:ℕ):ℝ)*saS k)^(m+1)) ((κe+KW)/nS k) 2 (Fk k) (|(nS k:ℝ)*εS k| * raiseCost ν 1)+
      srcTailB (nS k) ((nS k:ℝ)*εS k^2) 1 (wS 2 (κR*κS*κR) μs 1) (srcK1 ν (Real.exp (c*(1+1)))) (srcK1 ν (testCL c (HS k) (nS k))) (Dχ/testB (nS k)) 1 (testB (nS k)) (nS k))
    (η0S : ℕ → ℝ) (hη0S : ∀ k,η0S k=∑ i ∈ range (mTest (nS k)),max (eta1k k i) 0+
      ∑ i ∈ range (mTest (nS k)+1),(max (R1k k i) 0+max (lastk k i) 0)+max (srck k) 0)
    (endk : ℕ → ℝ) (hendk : ∀ k,endk k=slabEndErr (mTest (nS k)) (fun i => endErrB (2*i+4) (nS k) Kend (Fk k) (Fk k))
      (fun i => endErrB (2*i+4) (nS k) Kend (Fk k) (Fk k)) (fun _ => Fk k) (κe/nS k) 2)
    (ηk : ℕ → ℝ) (hηk : ∀ k,ηk k=((2*((mTest (nS k):ℝ)+1)+1)*η0S k)*T0+endk k) :
    ExpSmall nS ηk := by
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
  -- the level remainders
  have hR1 : ∀ iS : ℕ → ℕ,(∀ k,iS k ≤ mTest (nS k)) → Negl nS (fun k => max (R1k k (iS k)) 0) := by
    intro iS hi
    have h := negl_testRem hn p iS (hkA iS hi) (hiC iS hi) (b0:=ℓ1) hτw hKw hδw hCf hD0w hℓ hκe hKC hKX hsa' hHh hBd
      hQg hκg hτg hBd1 hQ1 hκ1 hτ1 hQ2 hκ2 hτ2 hT hAc hℓ hε0 hnε hF0 hFc hsa0 hsaC hH0 hH hTst1
    refine h.mono (Eventually.of_forall fun k => max_zero_abs_le ?_)
    rw [hR1k]
    exact testRem_mono_b0 ν (iS k) (nS k) (hε0 k) (hb0 k).1 (hb0 k).2 hκe hKC hsa' hHh hBd hQg hBd1 hQ1 hQ2
      (by linarith) (hsa0 k) (hH0 k) (by linarith [hTst1 k]) (hF0 k)
      (cperB_nonneg p (hε0 k) hAc (hF0 k)) p
  -- the descent sums
  have hnpos : ∀ k,0 ≤ (nS k:ℝ) := fun k => Nat.cast_nonneg _
  have dA := negl_desc_sums hn p hℓ εS hε0 hnε (Cg:=Cg) hc hDχ hC0 HS hH0 hH saS hsa0 hsa (σ:=2) (Cs:=κR*κS*κR)
    (μs:=μs) (by norm_num) hLk hCl hκ hμ (fun k => mixedCost44 ν (Real.exp (cd*(1+testB (nS k)))))
    (fun k => (mixed_cost_pos (Real.exp_pos _)).le)
    (coarse_mixed hn ν (fun k => Real.exp_pos _) (coarse_expB hn hcd _ (fun k => testB_le _)))
    UinS hU (fun k => KW/nS k) (fun _ => KW) (Coarse.const hn KW) (fun k => div_nonneg hKW (hnpos k))
    (fun k => le_rfl) (by positivity) hμs
  have dB := negl_desc_sums hn p hℓ εS hε0 hnε (Cg:=Cg) hc hDχ hC0 HS hH0 hH saS hsa0 hsa (σ:=1) (Cs:=κR*1*κR)
    (μs:=μs) zero_le_one (Lk:=2*((κR*1*κR)*(2*(1+1/μs))^3)) (by positivity) hCl hκ hμ
    (fun k => mixedCost44 ν (testCL c (HS k) (nS k))) (fun k => (mixed_cost_pos (hCLp k)).le)
    (coarse_mixed hn ν hCLp hCLc) UinS hU (fun _ => 0) (fun _ => 0) (Coarse.const hn 0) (fun _ => le_rfl)
    (fun k => by simp) (by positivity) hμs
  -- the level errors
  have hEta : ∀ iS : ℕ → ℕ,(∀ k,iS k < mTest (nS k)) → Negl nS (fun k => max (eta1k k (iS k)) 0) := by
    intro iS hi
    have hi' : ∀ k,iS k ≤ mTest (nS k) := fun k => (hi k).le
    have h := negl_eta1 hn ν iS (A:=1) (a:=1/ν) (σ:=2) (c:=cA) (b0:=ℓ1) (θ:=ξl/4) (κ:=κe) (by positivity)
      (by norm_num) hcA (hkA iS hi') (hiC iS hi')
      (Eventually.of_forall fun k => by have := hi k; have := hmSt k; omega) hℓ hnε
      (R1S:=fun k => max (R1k k (iS k)) 0) (hR1 iS hi') (KS:=fun _ => KW) (Coarse.const hn KW) hFc (dA.1 iS hi)
    refine h.mono (Eventually.of_forall fun k => max_zero_abs_le ?_)
    rw [heta1k]
    refine le_trans ?_ (eta1B_mono ν (iS k) (nS k) (div_nonneg hKW (hnpos k)) (hU k).1 (hU k).2 (by norm_num) hcA
      (hb0 k).1 (hb0 k).2 (by unfold Ustar; positivity))
    unfold eta1B; linarith [le_max_left (R1k k (iS k)) 0]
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
  have hLast : ∀ iS : ℕ → ℕ,(∀ k,iS k ≤ mTest (nS k)) → ExpSmall nS (fun k => lastk k (iS k)) := by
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
    have h := expSmall_lastInsB hn iS (C2:=34) (Cγ:=6*(2*((κR*1*κR)*(2*(1+1/μs))^3)*mixedCost44 ν (Real.exp (c*(1+1)))*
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
  -- the source term
  have hb0C : Coarse nS (fun k => (nS k:ℝ)*εS k^2) :=
    coarse_of_bdd (nS:=nS) hn (C:=ℓ1) (Eventually.of_forall fun k => by rw [abs_of_nonneg (hb0 k).1]; exact hnε k)
  have hXpC : Coarse nS (fun k => Dχ/testB (nS k)) :=
    coarse_of_bdd (nS:=nS) hn (C:=Dχ) (Eventually.of_forall fun k => by
      rw [abs_of_nonneg (hXp0 k)]; exact div_le_self hDχ (one_le_testB _))
  have hexpC : Coarse nS (fun k => Real.exp ((nS k:ℝ)*εS k^2*testB (nS k))) :=
    (coarse_expB hn hℓ _ (fun k => testB_le _)).mono (Eventually.of_forall fun k => by
      rw [abs_of_pos (Real.exp_pos _),abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.2 (by have := hB0 k; nlinarith [hnε k]))
  have hSgC : Coarse nS (fun k => ∑ m ∈ range (Pstar (nS k)),(((1+3:ℕ):ℝ)*saS k)^(m+1)) :=
    (coarse_insGeom hn hC0 hsa0 hsa).mono (Eventually.of_forall fun k => le_of_eq (by norm_num))
  have hSrc : Negl nS (fun k => max (srck k) 0) := by
    have h1 := negl_srcRemB hn (b0S:=fun k => (nS k:ℝ)*εS k^2) (GS:=fun _ => 1) (wS:=fun _ => wS 2 (κR*κS*κR) μs 1)
      (KS:=fun k => srcK1 ν (testCL c (HS k) (nS k))) (LS:=fun k => Dχ/testB (nS k)) (CS:=fun _ => 1)
      (BS:=fun k => testB (nS k)) hB0 hb0C (Coarse.const hn 1) (Coarse.const hn _) (coarse_srcK1 hn ν hCLp hCLc)
      hXpC (Coarse.const hn 1) hBc hSgC hexpC
    have h2 := ((negl_eps hn hℓ hnε).mul_coarse hn
      (Coarse.const hn (8*((κe+KW)*raiseCost ν 1)*(2:ℝ)^3*facW 0))).mul_coarse hn hFc
    have h3 := negl_srcTail hn (a:=1) one_pos (b0S:=fun k => (nS k:ℝ)*εS k^2) (GS:=fun _ => 1)
      (wS':=fun _ => wS 2 (κR*κS*κR) μs 1) (K1S:=fun _ => srcK1 ν (Real.exp (c*(1+1))))
      (KS:=fun k => srcK1 ν (testCL c (HS k) (nS k))) (LS:=fun k => Dχ/testB (nS k)) (CS:=fun _ => 1)
      (BS:=fun k => testB (nS k)) (N1S:=fun k => (nS k:ℝ)) hB0 hb0C (Coarse.const hn 1) (Coarse.const hn _)
      (Coarse.const hn _) (coarse_srcK1 hn ν hCLp hCLc) hXpC (Coarse.const hn 1) hBc hexpC (fun k => by simp)
    refine ((((h1.add hn h1)).add hn h2).add hn h3).mono ?_
    filter_upwards [npos_eventually hn] with k hk
    rw [abs_of_nonneg (le_max_right _ _)]
    refine max_le ((le_of_eq ?_).trans (le_abs_self _)) (abs_nonneg _)
    rw [hsrck]; unfold srcEtaB
    have hnk : (nS k:ℝ) ≠ 0 := by linarith
    rw [abs_of_nonneg (by have := hε0 k; positivity)]
    field_simp; ring
  -- the end-point error
  have hEnd : ExpSmall nS endk := by
    have hT : ∀ iS : ℕ → ℕ,(∀ k,iS k ≤ mTest (nS k)) → ExpSmall nS (fun k =>
        endErrB (2*iS k+4) (nS k) Kend (Fk k) (Fk k)+endErrB (2*iS k+4) (nS k) Kend (Fk k) (Fk k)+
          2*(((2*iS k+4:ℕ):ℝ)*(κe/nS k)*(2:ℝ)^(2*iS k+4-1)*Fk k^2)) := by
      intro iS hi
      have he := negl_endErrB hn iS (hkA iS hi) hKend hF0 hF0 hFc hFc
      have h2c : Coarse nS (fun k => (2:ℝ)^(2*iS k+4-1)) := by
        refine coarse_of_le_exp hn (C:=71) (by norm_num) ?_
        filter_upwards [eK] with k hK
        have hu := cutU_ge_one hK
        have h := poly_mono_29 hK hu
        rw [abs_of_nonneg (by positivity)]
        have hiR : ((2*iS k+4-1:ℕ):ℝ) ≤ 2*34*(1+(cutDegree (nS k):ℝ))+3 := by
          have h1 : (iS k:ℝ) ≤ mTest (nS k) := by exact_mod_cast hi k
          have h2 : ((2*iS k+4-1:ℕ):ℝ) = 2*(iS k:ℝ)+3 := by
            rw [show 2*iS k+4-1 = 2*iS k+3 by omega]; push_cast; ring
          rw [h2]; linarith [hm34 k]
        have e2 : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
        calc (2:ℝ)^(2*iS k+4-1) ≤ (Real.exp 1)^(2*iS k+4-1) := pow_le_pow_left₀ (by norm_num) e2 _
          _ = Real.exp ((2*iS k+4-1:ℕ):ℝ) := by rw [← Real.exp_nat_mul]; ring_nf
          _ ≤ _ := Real.exp_le_exp.2 (by nlinarith [h.1,h.2.1,h.2.2])
      have h3 := ((negl_rpow (nS:=nS) 1 one_pos).mul_coarse hn
        ((((hjC iS hi).mul hn (Coarse.const hn κe)).mul hn h2c).mul hn (hFc.pow hn 2))).mul_coarse hn
        (Coarse.const hn 2)
      refine Negl.expSmall hn (((he.add hn he).add hn h3).mono ?_)
      filter_upwards [npos_eventually hn] with k hk
      refine le_of_eq (congrArg _ ?_)
      rw [Real.rpow_neg_one]; field_simp
    have h := (expSmall_sum_range hn (fun k => mTest (nS k)) (C:=34) (by norm_num)
      (Eventually.of_forall fun k => hm34 k) (fun k i => endErrB (2*i+4) (nS k) Kend (Fk k) (Fk k)+
        endErrB (2*i+4) (nS k) Kend (Fk k) (Fk k)+2*(((2*i+4:ℕ):ℝ)*(κe/nS k)*(2:ℝ)^(2*i+4-1)*Fk k^2)) hT).const_mul hn 2
    exact h.mono (Eventually.of_forall fun k => le_of_eq (by rw [hendk]; unfold slabEndErr; rfl))
  -- assembly
  have hmp : ∀ k,mTest (nS k)=(mTest (nS k)-1)+1 := fun k => (Nat.succ_pred_eq_of_pos (mTest_pos _)).symm
  have hS1 : ExpSmall nS (fun k => ∑ i ∈ range (mTest (nS k)),max (eta1k k i) 0) := by
    have h := expSmall_sum_range hn (fun k => mTest (nS k)-1) (C:=34) (by norm_num)
      (Eventually.of_forall fun k => (Nat.cast_le.2 (Nat.sub_le _ _)).trans (hm34 k)) (fun k i => max (eta1k k i) 0)
      (fun iS hi => Negl.expSmall hn (hEta iS fun k => by have h := hi k; have := mTest_pos (nS k); simp only at h; omega))
    exact h.mono (Eventually.of_forall fun k => le_of_eq (by rw [← hmp k]))
  have hS2 : ExpSmall nS (fun k => ∑ i ∈ range (mTest (nS k)+1),(max (R1k k i) 0+max (lastk k i) 0)) :=
    expSmall_sum_range hn (fun k => mTest (nS k)) (C:=34) (by norm_num) (Eventually.of_forall fun k => hm34 k) _
      (fun iS hi => (Negl.expSmall hn (hR1 iS hi)).add hn ((hLast iS hi).mono
        (Eventually.of_forall fun k => max_zero_abs_le le_rfl)))
  have hη0 : ExpSmall nS η0S := ((hS1.add hn hS2).add hn (Negl.expSmall hn hSrc)).mono
    (Eventually.of_forall fun k => le_of_eq (by rw [hη0S]))
  have hη1 := hη0.mul_lin hn (g:=fun k => (2*((mTest (nS k):ℝ)+1)+1)*T0) (C:=71*T0) (by positivity)
    (Eventually.of_forall fun k => by
      rw [abs_of_nonneg (by positivity)]
      have := hm34 k; have : (0:ℝ) ≤ cutDegree (nS k) := Nat.cast_nonneg _
      nlinarith)
  exact (hη1.add hn hEnd).mono (Eventually.of_forall fun k => le_of_eq (by rw [hηk]; ring_nf))

end
end SlabHeat3D
