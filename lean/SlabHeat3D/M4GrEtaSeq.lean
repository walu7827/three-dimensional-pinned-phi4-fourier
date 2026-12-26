import SlabHeat3D.M4EnergyErr
import SlabHeat3D.M4LocShiftNegl
import SlabHeat3D.M4K8Sum
import SlabHeat3D.M4LastInsK8

/-!
# M4: the errors of le:gr-sum for the test are below every `e^{-Ck^8}`

pr:dir-energy feeds le:gr-sum into the penalty chain, which multiplies additive errors by
`e^{Ck^8}`. `gr_eta_small`: along the sequence of the test (the scales of `energy_seq`), the error
`η_0=\sum_{i<m}(\mathrm{loc}+\mathrm{desc})_+ +\sum_{i\le m}((\mathrm{shift})_++(\mathrm{last})_+)+(\mathrm{src})_+`
of `gr_slab_test` is `K8Small`. The localization, shift, descent and source parts are negligible
(`negl_locErr3`, `negl_shiftErr3`, `negl_desc_sums`, `negl_srcRemB`); the last insertion is
`K8Small` (`k8Small_lastInsB`, growing.tex: "`P_*/k^8\to\infty`"); the level sums have `O(k)` terms
(`k8Small_sum_range'`).
-/

namespace SlabHeat3D
open Filter Topology Finset EulerSum Set
noncomputable section

variable {nS : ℕ → ℕ}

/-- Sums over the levels, with the largest level inside the range. -/
theorem k8Small_sum_range' (mS : ℕ → ℕ) (hpos : ∀ k,0 < mS k) {A : ℝ} (hA : 0 ≤ A)
    (hm : ∀ k,(mS k:ℝ) ≤ A*(1+(cutDegree (nS k):ℝ)))
    (f : ℕ → ℕ → ℝ) (hf : ∀ iS : ℕ → ℕ,(∀ k,iS k < mS k) → K8Small nS (fun k => f k (iS k))) :
    K8Small nS (fun k => ∑ i ∈ range (mS k),f k i) := by
  classical
  refine (k8Small_sum_range mS hA hm (fun k i => if i < mS k then f k i else 0) fun iS hi => ?_).mono
    (Eventually.of_forall fun k => le_of_eq (congrArg _ (sum_congr rfl fun i hi => by
      rw [if_pos (mem_range.1 hi)])))
  set jS := fun k => if iS k < mS k then iS k else 0
  refine (hf jS fun k => by simp only [jS]; split_ifs with h; exacts [h,hpos k]).mono
    (Eventually.of_forall fun k => ?_)
  simp only [jS]; split_ifs with h
  · exact le_rfl
  · simp

set_option maxHeartbeats 8000000 in
/-- **The errors of le:gr-sum for the test are `K8Small`.** -/
theorem gr_eta_small (hn : Tendsto nS atTop atTop) {ν : ℝ} (p : 0<ν) {ℓ1 : ℝ} (hℓ : 0 ≤ ℓ1) (εS : ℕ → ℝ)
    (hε0 : ∀ k,0 ≤ εS k) (hnε : ∀ k,(nS k:ℝ)*εS k^2 ≤ ℓ1) {c Cg Dχ C0 : ℝ} (hc : 0 ≤ c) (hDχ : 0 ≤ Dχ)
    (hC0 : 0 ≤ C0) (HS : ℕ → ℝ) (hH0 : ∀ k,0 ≤ HS k) (hH : Coarse nS HS)
    (saS : ℕ → ℝ) (hsa0 : ∀ k,0 ≤ saS k) (hsa : ∀ᶠ k in atTop,saS k ≤ Real.exp (C0*((cutDegree (nS k):ℝ)*cutU (nS k))))
    (UinS : ℕ → ℝ) (hU : ∀ k,0 ≤ UinS k ∧ UinS k ≤ 1/ν) (YS : ℕ → ℝ) (hY : Coarse nS YS)
    {K cL Q κ τ₀ Q' Ac Bd' μs κR Cl κl μl Qi κi τi : ℝ} (hK : 0 ≤ K) (hQ : 0 ≤ Q) (hQ' : 0 ≤ Q')
    (hAc : 0 ≤ Ac) (hBd' : 0 ≤ Bd') (hμs : 0<μs) (hκR : 0 ≤ κR) (hCl : 0 ≤ Cl) (hκl : 0 ≤ κl) (hμl : 0<μl)
    (hQi : 0 ≤ Qi) (hκi : 0 ≤ κi) (hτi : 0<τi)
    (RS NS : ℕ → ℕ) (hR : Coarse nS (fun k => (RS k:ℝ)))
    (hcut1 : ∀ᶠ k in atTop,Real.exp (2*HS k*κ)*Real.exp (-τ₀*RS k) ≤ 1/nS k)
    (hcut2 : ∀ᶠ k in atTop,Real.exp (Tst (nS k)*K)*Real.exp (-cL*RS k) ≤ 1/nS k)
    (hN : Negl nS (fun k => (12/((NS k:ℝ)+1))^(1/4:ℝ)))
    (Fk : ℕ → ℝ) (hFk : ∀ k,Fk k=facW (mTest (nS k))*(((Pstar (nS k):ℝ)+1)*max (YS k) 0))
    (descS : ℕ → ℕ → ℕ → ℝ) (hdescS : ∀ k i l,descS k i l=descTestB ν (nS k) i l (εS k) ((nS k:ℝ)*εS k^2)
      (testB (nS k)) (testCL c (HS k) (nS k)) (testp Cg (nS k)) 1 (Dχ/testB (nS k))
      (|(nS k:ℝ)*εS k| * raiseCost ν 1) 1 (saS k) 1 (κR*1*κR) μs ((nS k:ℝ)^((1:ℝ)/20)) Cl κl μl
      (2*((κR*1*κR)*(2*(1+1/μs))^3)) (mixedCost44 ν (testCL c (HS k) (nS k))) (1/ν) (UinS k) 0
      (testKr0 ν ℓ1 (testCL c (HS k) (nS k)) (nS k)) (scTest (nS k)))
    (locE : ℕ → ℕ → ℝ) (hlocE : ∀ k i,locE k i=(nS k:ℝ)*εS k^2*locErr3 ν (εS k) K cL Q (Tst (nS k)) (RS k) (NS k)
      (2*i+4) (nS k) ((nS k:ℝ)^(-(1/8:ℝ))) (Fk k) (cperB ν (nS k) (2*i+4) (εS k) Ac (Fk k))+
      facW i*(Fk k*∑ l ∈ range (Pstar (nS k)+1),descS k i l))
    (shE : ℕ → ℕ → ℝ) (hshE : ∀ k i,shE k i=(nS k:ℝ)*εS k^2*(Fk k*shiftErr3 ν (εS k) κ τ₀ Q' (HS k) Bd' (saS k)
      (RS k) (2*i+4) (nS k) ((nS k:ℝ)^(-(1/8:ℝ))) (Fk k) (cperB ν (nS k) (2*i+4) (εS k) Ac (Fk k)) (Tst (nS k))))
    (qk : ℕ → ℕ → ℝ) (hqk : ∀ k i,qk k i=testRho ν (2*i+4) (nS k) (εS k) (saS k) (HS k) Qi κi τi Bd' (Tst (nS k))
      (Fk k) 0 (cperB ν (nS k) (2*i+4) (εS k) Ac (Fk k)))
    (lastE : ℕ → ℕ → ℝ) (hlastE : ∀ k i,lastE k i=lastInsB ((nS k:ℝ)*εS k^2) 1
      (lastSrcC (nS k) ((nS k:ℝ)*εS k^2) 1 (wS 1 (κR*1*κR) μs 1) (srcK1 ν (Real.exp (c*(1+1))))
        (srcK1 ν (testCL c (HS k) (nS k))) (Dχ/testB (nS k)) 1 (testB (nS k)) (nS k))
      (6*((2*i+4:ℕ):ℝ)*(∫ s in (0)..Ustar (nS k),kerG (2*((κR*1*κR)*(2*(1+1/μs))^3))
        (mixedCost44 ν (Real.exp (c*(1+1)))) (UinS k) 1 s))
      (∑ i' ∈ range i,∑ l ∈ range (Pstar (nS k)+1),descS k i' l)
      (((2*i+4:ℕ):ℝ)*(Bd'+Tst (nS k)^(-2:ℝ))) (qk k i) (testB (nS k)) i (Pstar (nS k)))
    (srcE : ℕ → ℝ) (hsrcE : ∀ k,srcE k=srcRemB (nS k) ((nS k:ℝ)*εS k^2) 1 1 (srcK1 ν (testCL c (HS k) (nS k)))
      (Dχ/testB (nS k)) 1 (testB (nS k)) (∑ m ∈ range (Pstar (nS k)),(((1+3:ℕ):ℝ)*saS k)^(m+1)))
    (η0S : ℕ → ℝ) (hη0S : ∀ k,η0S k=∑ i ∈ range (mTest (nS k)),max (locE k i) 0+
      ∑ i ∈ range (mTest (nS k)+1),(max (shE k i) 0+max (lastE k i) 0)+max (srcE k) 0) :
    K8Small nS η0S := by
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
  have hb0C : Coarse nS (fun k => (nS k:ℝ)*εS k^2) :=
    coarse_of_bdd (nS:=nS) hn (C:=ℓ1) (Eventually.of_forall fun k => by rw [abs_of_nonneg (hb0 k).1]; exact hnε k)
  have hiC : ∀ iS : ℕ → ℕ,(∀ k,iS k ≤ mTest (nS k)) → Coarse nS (fun k => (iS k:ℝ)) := fun iS hi =>
    hmS.mono (Eventually.of_forall fun k => by
      rw [abs_of_nonneg (Nat.cast_nonneg _),abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hi k)
  have hTst1 : ∀ k,1 ≤ Tst (nS k) := fun k => Real.one_le_exp (by
    have := cutU_nonneg (nS k); positivity)
  have hTc : Coarse nS (fun k => Tst (nS k)) := (coarse_Tst_rpow hn zero_le_one).mono
    (Eventually.of_forall fun k => by rw [Real.rpow_one])
  have hjC : ∀ iS : ℕ → ℕ,(∀ k,iS k ≤ mTest (nS k)) → Coarse nS (fun k => ((2*iS k+4:ℕ):ℝ)) := fun iS hi =>
    (((Coarse.const hn 2).mul hn (hiC iS hi)).add hn (Coarse.const hn 4)).mono (Eventually.of_forall fun k => by
      rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]; push_cast; exact le_rfl)
  have hmL : ∀ iS : ℕ → ℕ,(∀ k,iS k ≤ mTest (nS k)) →
      Negl nS (fun k => layerB ν (εS k) (nS k) ((nS k:ℝ)^(-(1/8:ℝ))) (2*iS k+4) (Fk k)) := fun iS hi =>
    negl_layerB hn p (fun k => 2*iS k+4) hℓ hε0 hnε hF0 hFc (hjC iS hi)
  have hCp : ∀ iS : ℕ → ℕ,(∀ k,iS k ≤ mTest (nS k)) →
      Negl nS (fun k => cperB ν (nS k) (2*iS k+4) (εS k) Ac (Fk k)) := fun iS hi =>
    (negl_cper hn p (FS:=Fk) (fun k => 2*iS k+4) (A:=Ac) hℓ hε0 hnε hF0 hFc (hjC iS hi)).mono
      (Eventually.of_forall fun k => le_of_eq (by unfold cperB; rfl))
  have hnpos : ∀ k,0 ≤ (nS k:ℝ) := fun k => Nat.cast_nonneg _
  -- the descent sums
  have dB := negl_desc_sums hn p hℓ εS hε0 hnε (Cg:=Cg) hc hDχ hC0 HS hH0 hH saS hsa0 hsa (σ:=1) (Cs:=κR*1*κR)
    (μs:=μs) zero_le_one (Lk:=2*((κR*1*κR)*(2*(1+1/μs))^3)) (by positivity) hCl hκl hμl
    (fun k => mixedCost44 ν (testCL c (HS k) (nS k))) (fun k => (mixed_cost_pos (hCLp k)).le)
    (coarse_mixed hn ν hCLp hCLc) UinS hU (fun _ => 0) (fun _ => 0) (Coarse.const hn 0) (fun _ => le_rfl)
    (fun k => by simp) (by positivity) hμs
  -- the localization errors
  have hLoc : ∀ iS : ℕ → ℕ,(∀ k,iS k < mTest (nS k)) → Negl nS (fun k => max (locE k (iS k)) 0) := by
    intro iS hi
    have hi' : ∀ k,iS k ≤ mTest (nS k) := fun k => (hi k).le
    have h1 := negl_locErr3 hn (ν:=ν) (fun k => 2*iS k+4) (hjC iS hi') (FS:=Fk)
      (JS:=fun k => cperB ν (nS k) (2*iS k+4) (εS k) Ac (Fk k)) (TS:=fun k => Tst (nS k))
      (δS:=fun k => (nS k:ℝ)^(-(1/8:ℝ))) RS NS (K:=K) (c:=cL) hQ hℓ hε0 hnε hF0 hFc
      (fun k => by linarith [hTst1 k]) hTc (hmL iS hi') (hCp iS hi') hR hcut2 hN
    have h2 := dB.1 iS hi
    have hfw := coarse_facW hn iS (Eventually.of_forall fun k => by have := hi k; have := hmSt k; omega)
    refine (((h1.mul_coarse hn hb0C).add hn ((h2.mul_coarse hn hFc).mul_coarse hn hfw))).mono
      (Eventually.of_forall fun k => max_zero_abs_le (le_of_eq ?_))
    rw [hlocE]; simp only [hdescS]; push_cast; ring
  -- the shift errors
  have hSh : ∀ iS : ℕ → ℕ,(∀ k,iS k ≤ mTest (nS k)) → Negl nS (fun k => max (shE k (iS k)) 0) := by
    intro iS hi
    have h1 := negl_shiftErr3 hn (ν:=ν) (fun k => 2*iS k+4) (hjC iS hi) (saS:=saS) (HS:=HS) (FS:=Fk)
      (JS:=fun k => cperB ν (nS k) (2*iS k+4) (εS k) Ac (Fk k)) (TS:=fun k => Tst (nS k))
      (δS:=fun k => (nS k:ℝ)^(-(1/8:ℝ))) RS (Q:=Q') (κ:=κ) (τ₀:=τ₀) hQ' hBd' hℓ hε0 hnε hsa0 hsaC hH0 hH hF0 hFc
      (hmL iS hi) (hCp iS hi) hTst1 hR hcut1
    refine ((h1.mul_coarse hn hFc).mul_coarse hn hb0C).mono
      (Eventually.of_forall fun k => max_zero_abs_le (le_of_eq ?_))
    rw [hshE]; push_cast; ring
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
  have hLast : ∀ iS : ℕ → ℕ,(∀ k,iS k ≤ mTest (nS k)) → K8Small nS (fun k => lastE k (iS k)) := by
    intro iS hi
    set A0 : ℝ := 2*(2*(ℓ1*(wS 1 (κR*1*κR) μs 1*srcK1 ν (Real.exp (c*(1+1))))*13)+1/2)+1 with hA0d
    have hEN := dB.2 iS hi
    have hEC := hNcoarse hEN
    have hQN := hqN iS hi
    have hQC := hNcoarse hQN
    have hG : Negl nS (fun k => (((iS k:ℝ)+1)*((Pstar (nS k):ℝ)+1)*4^(Pstar (nS k))*facW (iS k)^2)*
        ((∑ i' ∈ range (iS k),∑ l ∈ range (Pstar (nS k)+1),descTestB ν (nS k) i' l (εS k) ((nS k:ℝ)*εS k^2)
          (testB (nS k)) (testCL c (HS k) (nS k)) (testp Cg (nS k)) 1 (Dχ/testB (nS k))
          (|(nS k:ℝ)*εS k| * raiseCost ν 1) 1 (saS k) 1 (κR*1*κR) μs ((nS k:ℝ)^((1:ℝ)/20)) Cl κl μl
          (2*((κR*1*κR)*(2*(1+1/μs))^3)) (mixedCost44 ν (testCL c (HS k) (nS k))) (1/ν) (UinS k) 0
          (testKr0 ν ℓ1 (testCL c (HS k) (nS k)) (nS k)) (scTest (nS k)))^2+ℓ1*qk k (iS k)^2)) := by
      have hc1 : Coarse nS (fun k => ((iS k:ℝ)+1)*((Pstar (nS k):ℝ)+1)*4^(Pstar (nS k))*facW (iS k)^2) :=
        ((((hiC iS hi).add hn (Coarse.const hn 1)).mul hn hPS).mul hn h4P).mul hn
          ((coarse_facW hn iS (Eventually.of_forall fun k => by have := hi k; have := hmSt k; omega)).pow hn 2)
      have hs : Negl nS (fun k => (∑ i' ∈ range (iS k),∑ l ∈ range (Pstar (nS k)+1),descTestB ν (nS k) i' l (εS k)
          ((nS k:ℝ)*εS k^2) (testB (nS k)) (testCL c (HS k) (nS k)) (testp Cg (nS k)) 1 (Dχ/testB (nS k))
          (|(nS k:ℝ)*εS k| * raiseCost ν 1) 1 (saS k) 1 (κR*1*κR) μs ((nS k:ℝ)^((1:ℝ)/20)) Cl κl μl
          (2*((κR*1*κR)*(2*(1+1/μs))^3)) (mixedCost44 ν (testCL c (HS k) (nS k))) (1/ν) (UinS k) 0
          (testKr0 ν ℓ1 (testCL c (HS k) (nS k)) (nS k)) (scTest (nS k)))^2+ℓ1*qk k (iS k)^2) :=
        ((hEN.mul_coarse hn hEC).add hn ((hQN.mul_coarse hn hQC).mul_coarse hn (Coarse.const hn ℓ1))).mono
          (Eventually.of_forall fun k => le_of_eq (by ring_nf))
      exact (hs.mul_coarse hn hc1).mono (Eventually.of_forall fun k => le_of_eq (by ring_nf))
    have hG1 := (hG.tendsto hn).eventually (Iic_mem_nhds (by norm_num : (0:ℝ) < 1))
    have h := k8Small_lastInsB hn iS (C2:=34) (Cγ:=6*(2*((κR*1*κR)*(2*(1+1/μs))^3)*mixedCost44 ν (Real.exp (c*(1+1)))*
        ((1/ν)^4*1^2)*13)) (b1:=ℓ1) (σ:=1) (Bd:=Bd'+1) (A0:=A0) (by norm_num) (by positivity) hℓ (by positivity)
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
          (|(nS k:ℝ)*εS k| * raiseCost ν 1) 1 (saS k) 1 (κR*1*κR) μs ((nS k:ℝ)^((1:ℝ)/20)) Cl κl μl
          (2*((κR*1*κR)*(2*(1+1/μs))^3)) (mixedCost44 ν (testCL c (HS k) (nS k))) (1/ν) (UinS k) 0
          (testKr0 ν ℓ1 (testCL c (HS k) (nS k)) (nS k)) (scTest (nS k)))
      (fun k => by
        unfold lastInsA lastSrcC
        have := hTail0 k; have := (hb0 k).1; have := hq0 k (iS k)
        positivity)
      ?_ (BS:=fun k => testB (nS k)) hB0
      (eK.mono fun k hK => by unfold testB; exact max_le (by exact_mod_cast hK) le_rfl)
    · exact h.mono (Eventually.of_forall fun k => le_of_eq (by rw [hlastE]; simp only [hdescS]))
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
          (|(nS k:ℝ)*εS k| * raiseCost ν 1) 1 (saS k) 1 (κR*1*κR) μs ((nS k:ℝ)^((1:ℝ)/20)) Cl κl μl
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
  have hSrc : Negl nS (fun k => max (srcE k) 0) := by
    have h1 := negl_srcRemB hn (b0S:=fun k => (nS k:ℝ)*εS k^2) (GS:=fun _ => 1) (wS:=fun _ => 1)
      (KS:=fun k => srcK1 ν (testCL c (HS k) (nS k))) (LS:=fun k => Dχ/testB (nS k)) (CS:=fun _ => 1)
      (BS:=fun k => testB (nS k)) hB0 hb0C (Coarse.const hn 1) (Coarse.const hn _) (coarse_srcK1 hn ν hCLp hCLc)
      hXpC (Coarse.const hn 1) hBc hSgC hexpC
    exact h1.mono (Eventually.of_forall fun k => max_zero_abs_le (le_of_eq (by rw [hsrcE])))
  -- assembly
  have hS1 := k8Small_sum_range' (nS:=nS) (fun k => mTest (nS k)) (fun k => mTest_pos _) (A:=34) (by norm_num) hm34
    (fun k i => max (locE k i) 0) (fun iS hi => (hLoc iS hi).k8Small hn)
  have hS2 := k8Small_sum_range' (nS:=nS) (fun k => mTest (nS k)+1) (fun k => Nat.succ_pos _) (A:=35) (by norm_num)
    (fun k => by
      have := hm34 k; have : (0:ℝ) ≤ cutDegree (nS k) := Nat.cast_nonneg _
      push_cast; nlinarith)
    (fun k i => max (shE k i) 0+max (lastE k i) 0) (fun iS hi =>
      ((hSh iS fun k => Nat.lt_succ_iff.1 (hi k)).k8Small hn).add
        ((hLast iS fun k => Nat.lt_succ_iff.1 (hi k)).mono (Eventually.of_forall fun k => max_zero_abs_le le_rfl)))
  exact ((hS1.add hS2).add (hSrc.k8Small hn)).mono (Eventually.of_forall fun k => le_of_eq (by rw [hη0S]))

end

end SlabHeat3D
