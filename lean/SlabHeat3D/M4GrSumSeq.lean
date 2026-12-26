import SlabHeat3D.M4EnergySeq
import SlabHeat3D.M4GrSlabTest2
import SlabHeat3D.M4GrEtaSeq
import SlabHeat3D.M4CutChoice
import SlabHeat3D.M4GrDelta3
import SlabHeat3D.M4KerTail2
import SlabHeat3D.M4WeightLocU

/-!
# M4: le:gr-sum for the test along the sequence

pr:dir-energy uses, for `i>k`, the level form of le:gr-sum,
`s_iV_i+(1-δ_1)L_i\le(1+δ_1)L_{i-1}+B_*η_*`. `grsum_seq`: along the sequence of the test (the
scales of `energy_seq`), with the row cut `R=rgCut(H+T_*,…)`, the cube cut `N=\lfloor\min(n,M)/3\rfloor`,
`T=T_*` and the kernel tail `∫_{T_*}^{U_*}\|K\|\le C_k(1+T_*)^{-1/6}` (`kernel_tail`), the relative
error `δ` is eventually below `1` and the additive error `e=3B_*η_0` is below every `e^{-Ck^8}`
(`gr_eta_small`), so it survives the damping chain.
-/

namespace SlabHeat3D
open Filter Topology Finset EulerSum Set Matrix Tensor FiniteMin
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {nS : ℕ → ℕ}

set_option maxHeartbeats 16000000 in
/-- **le:gr-sum for the test along the sequence.** -/
theorem grsum_seq {ν : ℝ} (p : 0<ν) (nS MS : ℕ → ℕ) [∀ k,NeZero (MS k)] (εS : ℕ → ℝ)
    (hn : Tendsto nS atTop atTop) {aM : ℝ} (haM : 0<aM) (hM : ∀ k,aM*(nS k:ℝ) ≤ MS k)
    (hε0 : ∀ k,0 ≤ εS k) (hs : ∀ k,3*εS k<ν^4) (hε : Tendsto εS atTop (𝓝 0)) {ℓ : ℝ}
    (hnε : Tendsto (fun k => (nS k:ℝ)*εS k^2) atTop (𝓝 ℓ))
    {C0 : ℝ} (hC0 : 0 ≤ C0) (hco : Coarse nS (fun k => Tst (nS k)^C0))
    (ι : ℕ → Type) [hι : ∀ k,Fintype (ι k)] (a τ : ∀ k,ι k → ℝ) (z : ∀ k,ι k → ℤ × ℤ)
    (hdat : ∀ᶠ k in atTop,TstarProps ν C0 (nS k) (a k) (τ k) (z k)) :
    ∃ δS eS : ℕ → ℝ,K8Small nS eS ∧ (∀ k,0 ≤ eS k) ∧ ∀ᶠ k in atTop,0 ≤ δS k ∧ δS k<1 ∧
      ∀ G : Ten (SlabCoord (Site (nS k) (MS k))) 2,SlotSymmetric G.ofLp → ‖G‖=1 →
      ∀ i,1 ≤ i → i ≤ mTest (nS k) →
        scTest (nS k) i*(∫ u in (0)..testB (nS k),‖scSum p (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0)
          (scTest (nS k)) (a k) (τ k) (z k) (testChi (testB (nS k)))
          ((((nS k:ℝ)*εS k) • riseL (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k))⁻¹ 1) G)
          (Pstar (nS k)) i u‖^2)+
        (1-δS k)*(∫ u in (0)..testB (nS k),(nS k:ℝ)*εS k^2*inner ℝ (scSum p (hε0 k) (hs k) ((nS k:ℝ)*εS k^2)
          (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k) (z k) (testChi (testB (nS k)))
          ((((nS k:ℝ)*εS k) • riseL (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k))⁻¹ 1) G)
          (Pstar (nS k)) i u) (cSum (j:=2*i+4) (LamM (n:=nS k) (M:=MS k) ν) (scSum p (hε0 k) (hs k)
          ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k) (z k) (testChi (testB (nS k)))
          ((((nS k:ℝ)*εS k) • riseL (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k))⁻¹ 1) G)
          (Pstar (nS k)) i u))) ≤
        (1+δS k)*(∫ u in (0)..testB (nS k),(nS k:ℝ)*εS k^2*inner ℝ (scSum p (hε0 k) (hs k) ((nS k:ℝ)*εS k^2)
          (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k) (z k) (testChi (testB (nS k)))
          ((((nS k:ℝ)*εS k) • riseL (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k))⁻¹ 1) G)
          (Pstar (nS k)) (i-1) u) (cSum (j:=2*(i-1)+4) (LamM (n:=nS k) (M:=MS k) ν) (scSum p (hε0 k) (hs k)
          ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k) (z k) (testChi (testB (nS k)))
          ((((nS k:ℝ)*εS k) • riseL (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k))⁻¹ 1) G)
          (Pstar (nS k)) (i-1) u)))+eS k := by
  classical
  -- the size of `nε^2`
  obtain ⟨ℓ1,hℓ1⟩ := hnε.bddAbove_range
  have hnε1 : ∀ k,(nS k:ℝ)*εS k^2 ≤ ℓ1 := fun k => hℓ1 ⟨k,rfl⟩
  have hℓ10 : 0 ≤ ℓ1 := (by positivity : (0:ℝ) ≤ (nS 0:ℝ)*εS 0^2).trans (hnε1 0)
  -- the fixed inputs
  have hM' : ∀ k,(nS k:ℝ) ≤ (1/aM)*MS k := fun k => by
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ haM,mul_comm]; exact hM k
  obtain ⟨E0,c,hE0,hE0s,hc,hdec⟩ := slab_position_decay_q p (A:=1/aM) (by positivity)
  obtain ⟨E1,Ck,hE1,hE1s,hCk,hkt⟩ := kernel_tail p (A:=1/aM) (by positivity)
  obtain ⟨Cg,hCg⟩ := gr_P_cost p C0 hC0
  obtain ⟨μ,hμ,κ,hκ,Cl,hCl,hloc⟩ := flow_hloc p
  obtain ⟨Dχ,hDχ0,hDχ⟩ := chi0_deriv_bound
  obtain ⟨μs,hμs,κR,hκR,hroot⟩ := root_cloc p
  obtain ⟨K,cL,Q,κ',τ₀,Q',Ds,cl0,Ac,κi,τi,Qi,Bd',hK,hcL,hQ,hκ',hτ₀,hQ',hDs,hcl0,hAc,hκi,hτi,hQi,hBd',hgr⟩ :=
    gr_slab_test2 p
  -- the scales of slab `k`
  set Bk : ℕ → ℝ := fun k => testB (nS k) with hBkd
  set mk : ℕ → ℕ := fun k => mTest (nS k) with hmkd
  set Pk : ℕ → ℕ := fun k => Pstar (nS k) with hPkd
  set Hk : ℕ → ℝ := fun k => Tst (nS k)^C0 with hHkd
  set b0k : ℕ → ℝ := fun k => (nS k:ℝ)*εS k^2 with hb0kd
  set TLk : ℕ → ℝ := fun k => ((mk k:ℝ)+2*Pk k+3)*(nS k*Bk k+2*Hk k) with hTLkd
  set CLk : ℕ → ℝ := fun k => testCL c (Hk k) (nS k) with hCLkd
  set C1 : ℝ := Real.exp (c*(1+1)) with hC1d
  set pk : ℕ → ℝ := fun k => testp Cg (nS k) with hpkd
  set Xp : ℕ → ℝ := fun k => Dχ/Bk k with hXpd
  set Kr0k : ℕ → ℝ := fun k => testKr0 ν ℓ1 (CLk k) (nS k) with hKr0d
  set S0bk : ℕ → ℝ := fun k => |(nS k:ℝ)*εS k| * raiseCost ν 1 with hS0bd
  set sak : ℕ → ℝ := fun k => ∑ i,|a k i| with hsakd
  set Rdk : ℕ → ℝ := fun k => (nS k:ℝ)^((1:ℝ)/20) with hRdkd
  set Uin : ℕ → ℝ := fun k => ‖(hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k))⁻¹‖ with hUind
  -- one size for the recursion
  obtain ⟨YS,hYc,hYev⟩ := recF_test (ν:=ν) hn hℓ10 εS hε0 hnε1 (Cg:=Cg) hc hDχ0 Hk
    (fun k => Real.rpow_nonneg (by unfold Tst; positivity) _) hco
  set Fk : ℕ → ℝ := fun k => facW (mk k)*(((Pk k:ℝ)+1)*max (YS k) 0) with hFkd
  -- the cuts
  have hTc : Coarse nS (fun k => Tst (nS k)) := (coarse_Tst_rpow hn zero_le_one).mono
    (Eventually.of_forall fun k => by rw [Real.rpow_one])
  have hTst1 : ∀ k,1 ≤ Tst (nS k) := fun k => Real.one_le_exp (by
    have := cutU_nonneg (nS k); positivity)
  have hH0 : ∀ k,0 ≤ Hk k := fun k => Real.rpow_nonneg (by linarith [hTst1 k]) _
  set RS : ℕ → ℕ := fun k => rgCut (Hk k+Tst (nS k)) (max κ' K) (min τ₀ cL) (nS k) with hRSd
  set NS : ℕ → ℕ := fun k => min (nS k) (MS k)/3 with hNSd
  have hRc : Coarse nS (fun k => (RS k:ℝ)) :=
    coarse_rgCut hn (HS:=fun k => Hk k+Tst (nS k)) (fun k => by linarith [hH0 k,hTst1 k]) (hco.add hn hTc)
      (le_max_of_le_left hκ') (lt_min hτ₀ hcL)
  have hnpos := npos_eventually hn
  have hcut1 : ∀ᶠ k in atTop,Real.exp (2*Hk k*κ')*Real.exp (-τ₀*RS k) ≤ 1/nS k := hnpos.mono fun k hk =>
    (rgCut_two (hH0 k) (by linarith [hTst1 k]) hκ' hK hτ₀ hcL (by linarith)).1
  have hcut2 : ∀ᶠ k in atTop,Real.exp (Tst (nS k)*K)*Real.exp (-cL*RS k) ≤ 1/nS k := hnpos.mono fun k hk =>
    (rgCut_two (hH0 k) (by linarith [hTst1 k]) hκ' hK hτ₀ hcL (by linarith)).2
  have hNn := negl_cubeCut hn MS haM (Eventually.of_forall hM)
  -- the errors of slab `k`
  set descS : ℕ → ℕ → ℕ → ℝ := fun k i l => descTestB ν (nS k) i l (εS k) ((nS k:ℝ)*εS k^2)
      (testB (nS k)) (testCL c (Hk k) (nS k)) (testp Cg (nS k)) 1 (Dχ/testB (nS k))
      (|(nS k:ℝ)*εS k| * raiseCost ν 1) 1 (sak k) 1 (κR*1*κR) μs ((nS k:ℝ)^((1:ℝ)/20)) Cl κ μ
      (2*((κR*1*κR)*(2*(1+1/μs))^3)) (mixedCost44 ν (testCL c (Hk k) (nS k))) (1/ν) (Uin k) 0
      (testKr0 ν ℓ1 (testCL c (Hk k) (nS k)) (nS k)) (scTest (nS k)) with hdescSd
  set locE : ℕ → ℕ → ℝ := fun k i => (nS k:ℝ)*εS k^2*locErr3 ν (εS k) K cL Q (Tst (nS k)) (RS k) (NS k)
      (2*i+4) (nS k) ((nS k:ℝ)^(-(1/8:ℝ))) (Fk k) (cperB ν (nS k) (2*i+4) (εS k) Ac (Fk k))+
      facW i*(Fk k*∑ l ∈ range (Pstar (nS k)+1),descS k i l) with hlocEd
  set shE : ℕ → ℕ → ℝ := fun k i => (nS k:ℝ)*εS k^2*(Fk k*shiftErr3 ν (εS k) κ' τ₀ Q' (Hk k) Bd' (sak k)
      (RS k) (2*i+4) (nS k) ((nS k:ℝ)^(-(1/8:ℝ))) (Fk k) (cperB ν (nS k) (2*i+4) (εS k) Ac (Fk k)) (Tst (nS k))) with hshEd
  set qk : ℕ → ℕ → ℝ := fun k i => testRho ν (2*i+4) (nS k) (εS k) (sak k) (Hk k) Qi κi τi Bd' (Tst (nS k))
      (Fk k) 0 (cperB ν (nS k) (2*i+4) (εS k) Ac (Fk k)) with hqkd
  set lastE : ℕ → ℕ → ℝ := fun k i => lastInsB ((nS k:ℝ)*εS k^2) 1
      (lastSrcC (nS k) ((nS k:ℝ)*εS k^2) 1 (wS 1 (κR*1*κR) μs 1) (srcK1 ν (Real.exp (c*(1+1))))
        (srcK1 ν (testCL c (Hk k) (nS k))) (Dχ/testB (nS k)) 1 (testB (nS k)) (nS k))
      (6*((2*i+4:ℕ):ℝ)*(∫ s in (0)..Ustar (nS k),kerG (2*((κR*1*κR)*(2*(1+1/μs))^3))
        (mixedCost44 ν (Real.exp (c*(1+1)))) (Uin k) 1 s))
      (∑ i' ∈ range i,∑ l ∈ range (Pstar (nS k)+1),descS k i' l)
      (((2*i+4:ℕ):ℝ)*(Bd'+Tst (nS k)^(-2:ℝ))) (qk k i) (testB (nS k)) i (Pstar (nS k)) with hlastEd
  set srcE : ℕ → ℝ := fun k => srcRemB (nS k) ((nS k:ℝ)*εS k^2) 1 1 (srcK1 ν (testCL c (Hk k) (nS k)))
      (Dχ/testB (nS k)) 1 (testB (nS k)) (∑ m ∈ range (Pstar (nS k)),(((1+3:ℕ):ℝ)*sak k)^(m+1)) with hsrcEd
  set η0S : ℕ → ℝ := fun k => ∑ i ∈ range (mTest (nS k)),max (locE k i) 0+
      ∑ i ∈ range (mTest (nS k)+1),(max (shE k i) 0+max (lastE k i) 0)+max (srcE k) 0 with hη0Sd
  have hη0K : K8Small nS η0S :=
    gr_eta_small hn p hℓ10 εS hε0 hnε1 (Cg:=Cg) hc hDχ0 hC0 Hk hH0 hco sak
      (fun k => sum_nonneg fun _ _ => abs_nonneg _) (hdat.mono fun k hk => hk.2.2.1.trans (le_of_eq (by
        unfold Tst; rw [← Real.exp_mul,mul_comm]))) Uin
      (fun k => ⟨norm_nonneg _,hinv_norm p (hε0 k) (hs k)⟩) YS hYc hK hQ hQ' hAc hBd' hμs hκR hCl hκ hμ hQi hκi hτi
      RS NS hRc hcut1 hcut2 hNn Fk (fun k => rfl) descS (fun k i l => rfl) locE (fun k i => rfl) shE (fun k i => rfl)
      qk (fun k i => rfl) lastE (fun k i => rfl) srcE (fun k => rfl) η0S (fun k => rfl)
  -- the outputs
  set δS : ℕ → ℝ := fun k => Ds*(1+Tst (nS k))^(-(1:ℝ)/6)+6*(Ck*(1+Tst (nS k))^(-(1:ℝ)/6))/cl0+
    Tst (nS k)^(-2:ℝ)/cl0 with hδSd
  have hm0 : ∀ x : ℝ,0 ≤ max x 0 := fun x => le_max_right _ _
  have hη00 : ∀ k,0 ≤ η0S k := fun k => by
    have h1 : 0 ≤ ∑ i ∈ range (mTest (nS k)),max (locE k i) 0 := sum_nonneg fun _ _ => hm0 _
    have h2 : 0 ≤ ∑ i ∈ range (mTest (nS k)+1),(max (shE k i) 0+max (lastE k i) 0) :=
      sum_nonneg fun _ _ => add_nonneg (hm0 _) (hm0 _)
    simp only [η0S]; linarith [hm0 (srcE k)]
  have hB0 : ∀ k,0 ≤ Bk k := fun k => by linarith [one_le_testB (nS k)]
  refine ⟨δS,fun k => 3*Bk k*η0S k,?_,fun k => by have := hB0 k; have := hη00 k; positivity,?_⟩
  · refine (hη0K.mul_exp (C0:=8) (by norm_num) (g:=fun k => 3*Bk k) (Eventually.of_forall fun k => ?_)).mono
      (Eventually.of_forall fun k => le_of_eq (by ring_nf))
    rw [abs_of_nonneg (by have := hB0 k; positivity)]
    have h := count_le_exp (A:=3) (x:=(cutDegree (nS k):ℝ)) (by norm_num) (Nat.cast_nonneg _)
      (m:=3*Bk k) (by have := testB_le (nS k); simp only [Bk]; linarith)
    refine h.trans (le_of_eq ?_); norm_num
  -- the eventual facts
  have e1 : ∀ᶠ k in atTop,1 ≤ nS k := hn.eventually (eventually_ge_atTop 1)
  have e4 : ∀ᶠ k in atTop,εS k ≤ E0 := hε.eventually (Iic_mem_nhds hE0)
  have e4' : ∀ᶠ k in atTop,εS k ≤ E1 := hε.eventually (Iic_mem_nhds hE1)
  have eTU : ∀ᶠ k in atTop,Tst (nS k) ≤ Ustar (nS k) := by
    filter_upwards [hTc (1/10000) (by norm_num)] with k hk
    rw [abs_of_nonneg (by linarith [hTst1 k])] at hk; exact hk
  have eδ := gr_delta_seq3 hn hDs hCk hcl0
  filter_upwards [e1,e4,e4',hdat,eTU,hYev,eδ] with k h1 h4 h4' hd hTU hY hδ
  have hT6 : 0 ≤ (1+Tst (nS k))^(-(1:ℝ)/6) := Real.rpow_nonneg (by linarith [hTst1 k]) _
  refine ⟨by simp only [δS]; have := Real.rpow_nonneg (by linarith [hTst1 k] : (0:ℝ) ≤ Tst (nS k)) (-2:ℝ); positivity,
    hδ.1,?_⟩
  intro G hG hG1 i hi1 him
  have hn0 : 0 < nS k := h1
  have hnr : (1:ℝ) ≤ nS k := by exact_mod_cast h1
  have hnr0 : (0:ℝ) < nS k := by linarith
  have hB1 : 1 ≤ Bk k := one_le_testB _
  have hBp : 0 < Bk k := by linarith
  obtain ⟨h2T,happ,hsa',hτ',hρ1,hρ2⟩ := hd
  have hH := hH0 k
  -- the decay windows
  have hTL0 : 0 ≤ TLk k := by simp only [TLk]; positivity
  have decayL : ∀ u ∈ Icc (0:ℝ) (TLk k),positionMaximum (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k))
      (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k))⁻¹ u ≤ CLk k*(1+u)^(-((7:ℝ)/6)) := by
    intro u hu
    exact hdec (TLk k/nS k) (by positivity) (nS k) (MS k) (hM' k) (εS k) (hε0 k) h4 (hs k) u hu.1
      (by rw [div_mul_cancel₀ _ hnr0.ne']; exact hu.2)
  have decay1 : ∀ u ∈ Icc (0:ℝ) (nS k),positionMaximum (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k))
      (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k))⁻¹ u ≤ C1*(1+u)^(-((7:ℝ)/6)) := by
    intro u hu
    exact hdec 1 zero_le_one (nS k) (MS k) (hM' k) (εS k) (hε0 k) h4 (hs k) u hu.1 (by rw [one_mul]; exact hu.2)
  -- the insertion bound
  have hlogT : 0 ≤ Real.log (2+Tst (nS k)) := Real.log_nonneg (by linarith [hTst1 k])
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
    have hm0' : 0 ≤ max Cg 0 := le_max_right _ _
    calc Cg*(((2*i+4:ℕ):ℝ)+1)*Real.log (2+Tst (nS k)) ≤ max Cg 0*(((2*i+4:ℕ):ℝ)+1)*Real.log (2+Tst (nS k)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hj0) hlogT
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj hm0') hlogT
  have hp0 : 0 ≤ pk k := (Real.exp_pos _).le
  -- the cutoff
  have hX : ∀ u ∈ Icc 0 (Bk k),|testChi (Bk k) u| ≤ 1 := fun u _ => testChi_abs_le _ _
  have hX' : ∀ u ∈ Icc 0 (Bk k),|testChi' (Bk k) u| ≤ Xp k := fun u _ => testChi'_abs_le hBp hDχ u
  have hL : 0 ≤ Xp k := div_nonneg hDχ0 hBp.le
  have hLip : ∀ r ∈ Icc 0 (Bk k),∀ u ∈ Icc 0 r,|testChi (Bk k) u-testChi (Bk k) r| ≤ Xp k*(r-u) :=
    fun r _ u hu => testChi_lip hBp hDχ hu.2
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
    refine (riseK_le hn0 hrQ hBp.le (hnε1 k) i').trans ?_
    have hi'' : (i':ℝ) ≤ mk k := by exact_mod_cast hi'
    have : (2*(i':ℝ)+4) ≤ 2*(mk k:ℝ)+4 := by linarith
    exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
  have hS0b : ‖(((nS k:ℝ)*εS k) • riseL (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k))⁻¹ 1) G‖ ≤
      S0bk k := by
    rw [ContinuousLinearMap.smul_apply,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((riseL_le p (hε0 k) (hs k) 1 G).trans (by rw [hG1,mul_one])) (abs_nonneg _)
  have hY0 : 0 ≤ max (YS k) 0 := le_max_right _ _
  have hF : ∀ i ≤ mk k,facW i*∑ l ∈ range (Pk k+1),recF (nS k) ν (εS k)
      (coarseB (riseK (nS k) ν (εS k) (CLk k) (Bk k)) (b0k k*pk k*Bk k) (x00 (nS k) ν (εS k) (CLk k) (Bk k) 1 1))
      (coarseB (riseK (nS k) ν (εS k) (CLk k) (Bk k)) (b0k k*pk k*Bk k) (x00 (nS k) ν (εS k) (CLk k) (Bk k) (Xp k) 1))
      (scTest (nS k)) (b0k k) (pk k) 1 (S0bk k) i l ≤ Fk k := by
    intro i hi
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
  -- the errors are below `η_0`
  have hle1 : ∀ i < mk k,locE k i ≤ η0S k := by
    intro i hi
    have h := single_le_sum (f:=fun i => max (locE k i) 0) (fun _ _ => hm0 _) (mem_range.2 hi)
    have h2 : 0 ≤ ∑ i ∈ range (mTest (nS k)+1),(max (shE k i) 0+max (lastE k i) 0) :=
      sum_nonneg fun _ _ => add_nonneg (hm0 _) (hm0 _)
    simp only [η0S]; linarith [le_max_left (locE k i) 0,hm0 (srcE k)]
  have hle2 : ∀ i ≤ mk k,max (shE k i) 0+max (lastE k i) 0 ≤ η0S k := by
    intro i hi
    have h := single_le_sum (f:=fun i => max (shE k i) 0+max (lastE k i) 0) (fun _ _ => add_nonneg (hm0 _) (hm0 _))
      (mem_range.2 (Nat.lt_succ_of_le hi))
    have h1 : 0 ≤ ∑ i ∈ range (mTest (nS k)),max (locE k i) 0 := sum_nonneg fun _ _ => hm0 _
    simp only [η0S]; linarith [hm0 (srcE k)]
  have hle3 : srcE k ≤ η0S k := by
    have h1 : 0 ≤ ∑ i ∈ range (mTest (nS k)),max (locE k i) 0 := sum_nonneg fun _ _ => hm0 _
    have h2 : 0 ≤ ∑ i ∈ range (mTest (nS k)+1),(max (shE k i) 0+max (lastE k i) 0) :=
      sum_nonneg fun _ _ => add_nonneg (hm0 _) (hm0 _)
    simp only [η0S]; linarith [le_max_left (srcE k) 0]
  have hlsh : ∀ i ≤ mk k,shE k i ≤ η0S k := fun i hi => by
    linarith [hle2 i hi,le_max_left (shE k i) 0,hm0 (lastE k i)]
  have hlla : ∀ i ≤ mk k,lastE k i ≤ 2*η0S k := fun i hi => by
    linarith [hle2 i hi,le_max_left (lastE k i) 0,hm0 (shE k i),hη00 k]
  have hTst0 : 0 ≤ Tst (nS k) := by linarith [hTst1 k]
  have hKt := hkt (nS k) (MS k) (hM' k) (εS k) (hε0 k) h4' (hs k) hTst0 hTU hUs
  have hMk : 1 ≤ MS k := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have key := (hgr (nS k) (MS k) (hε0 k) (hs k) hn0 (Sum.inl (0,0)) (b0k k) (Hk k) (scTest (nS k)) (a k) (τ k) (z k)
    (testChi_hasDerivAt (Bk k)) (testChi'_cont (Bk k)) (testChi_zero (Bk k)) G hG hG1 (Pk k) (mk k)
    (C:=CLk k) (C1:=C1) (B:=Bk k) (p:=pk k) (Xχ':=Xp k) (Tst:=TLk k) (Rd:=Rdk k) (Cl:=Cl) (κl:=κ) (μl:=μ)
    (μs:=μs) (κR:=κR) (Kr0:=Kr0k k) (T:=Tst (nS k)) (Kt:=Ck*(1+Tst (nS k))^(-(1:ℝ)/6)) (F:=Fk k) (η0:=η0S k)
    (S0b:=S0bk k) (N:=NS k) (R:=RS k)
    rfl hH hτ' (scTest_nonneg _) hC1 hCL hBp.le hp0 hpk hX hX' hL hLip le_rfl decayL decay1 hUB hRd hCl hμ hκ
    (hloc (nS k) (MS k) (hε0 k) (hs k)) hμs hκR (hroot (nS k) (MS k) (hε0 k) (hs k)).1
    (hroot (nS k) (MS k) (hε0 k) (hs k)).2.1 hKr0 hKr hTst0 hTU hKt hδ.1 hδ.2 (cubeCut_props hMk).1
    (cubeCut_props hMk).2 happ hρ1 hρ2 hS0b hF hle1 hlsh hle3 hlla).2 i hi1 him
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero] at key
  refine key.trans (le_of_eq ?_)
  ring

end
end SlabHeat3D
