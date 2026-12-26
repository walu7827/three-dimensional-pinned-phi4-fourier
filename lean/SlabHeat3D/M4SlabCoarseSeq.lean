import SlabHeat3D.M4DescSeq

/-!
# M4: the coarse size of the test windows along the sequence

growing.tex, le:gr-coarse: every window `Z_{i,l}` of the test has `‖Z‖+\sqrt n‖𝖢Z‖` below the
coarse factor `F_{i,l}` (`rec_slab_F0_le`), and these factors are uniformly coarse on the ranges
`i\le m`, `l\le P_*` (`recF_test`). `slab_coarse_seq` records this along the sequence of the test,
for every normalized symmetric source; `slabSum_coarse_seq` sums the windows.
-/

namespace SlabHeat3D
open Filter Topology Finset EulerSum Set Matrix Tensor FiniteMin
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 16000000 in
/-- **The coarse size of the test windows along the sequence.** -/
theorem slab_coarse_seq {ν : ℝ} (p : 0<ν) (nS MS : ℕ → ℕ) [∀ k,NeZero (MS k)] (εS : ℕ → ℝ)
    (hn : Tendsto nS atTop atTop) {aM : ℝ} (haM : 0<aM) (hM : ∀ k,aM*(nS k:ℝ) ≤ MS k)
    (hε0 : ∀ k,0 ≤ εS k) (hs : ∀ k,3*εS k<ν^4) (hε : Tendsto εS atTop (𝓝 0)) {ℓ : ℝ}
    (hnε : Tendsto (fun k => (nS k:ℝ)*εS k^2) atTop (𝓝 ℓ))
    {C0 : ℝ} (hC0 : 0 ≤ C0) (hco : Coarse nS (fun k => Tst (nS k)^C0))
    (ι : ℕ → Type) [hι : ∀ k,Fintype (ι k)] (a τ : ∀ k,ι k → ℝ) (z : ∀ k,ι k → ℤ × ℤ)
    (hdat : ∀ᶠ k in atTop,TstarProps ν C0 (nS k) (a k) (τ k) (z k)) :
    ∃ YS : ℕ → ℝ,Coarse nS YS ∧ (∀ k,0 ≤ YS k) ∧ ∀ᶠ k in atTop,
      ∀ G : Ten (SlabCoord (Site (nS k) (MS k))) 2,SlotSymmetric G.ofLp → ‖G‖=1 →
      ∀ i ≤ mTest (nS k),∀ l ≤ Pstar (nS k),∀ r ∈ Icc 0 (testB (nS k)),
        ‖recSlab (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k))
            (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k))⁻¹ (εS k) ((nS k:ℝ)*εS k^2)
            (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k) (z k) (testChi (testB (nS k)))
            ((((nS k:ℝ)*εS k) • riseL (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k))⁻¹ 1) G) i l r‖+
          Real.sqrt (nS k)*‖cSum (j:=2*i+4) (energyDriftMatrix (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k)))ᵀ
            (recSlab (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k))
            (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k))⁻¹ (εS k) ((nS k:ℝ)*εS k^2)
            (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k) (z k) (testChi (testB (nS k)))
            ((((nS k:ℝ)*εS k) • riseL (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k))⁻¹ 1) G) i l r)‖ ≤
          YS k := by
  classical
  obtain ⟨ℓ1,hℓ1⟩ := hnε.bddAbove_range
  have hnε1 : ∀ k,(nS k:ℝ)*εS k^2 ≤ ℓ1 := fun k => hℓ1 ⟨k,rfl⟩
  have hℓ10 : 0 ≤ ℓ1 := (by positivity : (0:ℝ) ≤ (nS 0:ℝ)*εS 0^2).trans (hnε1 0)
  have hM' : ∀ k,(nS k:ℝ) ≤ (1/aM)*MS k := fun k => by
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ haM,mul_comm]; exact hM k
  obtain ⟨E0,c,hE0,hE0s,hc,hdec⟩ := slab_position_decay_q p (A:=1/aM) (by positivity)
  obtain ⟨Cg,hCg⟩ := gr_P_cost p C0 hC0
  obtain ⟨μ,hμ,κ,hκ,Cl,hCl,hloc⟩ := flow_hloc p
  obtain ⟨Dχ,hDχ0,hDχ⟩ := chi0_deriv_bound
  obtain ⟨μs,hμs,κR,hκR,hroot⟩ := root_cloc p
  set Bk : ℕ → ℝ := fun k => testB (nS k) with hBkd
  set mk : ℕ → ℕ := fun k => mTest (nS k) with hmkd
  set Pk : ℕ → ℕ := fun k => Pstar (nS k) with hPkd
  set Hk : ℕ → ℝ := fun k => Tst (nS k)^C0 with hHkd
  set b0k : ℕ → ℝ := fun k => (nS k:ℝ)*εS k^2 with hb0kd
  set TLk : ℕ → ℝ := fun k => ((mk k:ℝ)+2*Pk k+3)*(nS k*Bk k+2*Hk k) with hTLkd
  set CLk : ℕ → ℝ := fun k => testCL c (Hk k) (nS k) with hCLkd
  set pk : ℕ → ℝ := fun k => testp Cg (nS k) with hpkd
  set Xp : ℕ → ℝ := fun k => Dχ/Bk k with hXpd
  set Kr0k : ℕ → ℝ := fun k => testKr0 ν ℓ1 (CLk k) (nS k) with hKr0d
  set S0bk : ℕ → ℝ := fun k => |(nS k:ℝ)*εS k| * raiseCost ν 1 with hS0bd
  set sak : ℕ → ℝ := fun k => ∑ i,|a k i| with hsakd
  set Rdk : ℕ → ℝ := fun k => (nS k:ℝ)^((1:ℝ)/20) with hRdkd
  set Uin : ℕ → ℝ := fun k => ‖(hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k))⁻¹‖ with hUind
  have hTst1 : ∀ k,1 ≤ Tst (nS k) := fun k => Real.one_le_exp (by
    have := cutU_nonneg (nS k); positivity)
  have hH0 : ∀ k,0 ≤ Hk k := fun k => Real.rpow_nonneg (by linarith [hTst1 k]) _
  obtain ⟨YS,hYc,hYev⟩ := recF_test (ν:=ν) hn hℓ10 εS hε0 hnε1 (Cg:=Cg) hc hDχ0 Hk hH0 hco
  refine ⟨fun k => max (YS k) 0,hYc.mono (Eventually.of_forall fun k => by
    rw [abs_of_nonneg (le_max_right _ _)]; exact max_le (le_abs_self _) (abs_nonneg _)),fun k => le_max_right _ _,?_⟩
  have hdat := hdat.and hYev
  have e1 : ∀ᶠ k in atTop,1 ≤ nS k := hn.eventually (eventually_ge_atTop 1)
  have e4 : ∀ᶠ k in atTop,εS k ≤ E0 := hε.eventually (Iic_mem_nhds hE0)
  filter_upwards [e1,e4,hdat] with k h1 h4 hdY
  obtain ⟨hd,hY⟩ := hdY
  intro G hG hG1 i him l hl r hr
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
  -- the coarse size of the window
  have hnB : (nS k:ℝ)*Bk k ≤ TLk k := by
    have : (0:ℝ) ≤ ((mk k:ℝ)+2*Pk k+2)*(nS k*Bk k+2*Hk k) := by positivity
    simp only [TLk]; nlinarith
  have decayB : ∀ u ∈ Icc (0:ℝ) (nS k*Bk k),positionMaximum (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k))
      (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k))⁻¹ u ≤ CLk k*(1+u)^(-((7:ℝ)/6)) :=
    fun u hu => decayL u ⟨hu.1,hu.2.trans hnB⟩
  have hb00 : 0 ≤ b0k k := by simp only [b0k]; positivity
  have hχc : Continuous (testChi (Bk k)) :=
    continuous_iff_continuousAt.2 fun r => (testChi_hasDerivAt (Bk k) r).continuousAt
  have hx0 : 0 ≤ x00 (nS k) ν (εS k) (CLk k) (Bk k) 1 ‖G‖ := by unfold x00; positivity
  have hx0' : 0 ≤ x00 (nS k) ν (εS k) (CLk k) (Bk k) (Xp k) ‖G‖ := by unfold x00; positivity
  have h00 := rec00_rise p (hε0 k) (hs k) hn0 (b0k k) (Hk k) (scTest (nS k)) (a k) (τ k) (z k) hχc G
    (scTest_nonneg _ 0) hCL hBp.le hX decayB
  have h00' := rec00_rise p (hε0 k) (hs k) hn0 (b0k k) (Hk k) (scTest (nS k)) (a k) (τ k) (z k) (testChi'_cont (Bk k)) G
    (scTest_nonneg _ 0) hCL hBp.le hX' decayB
  have hRF := rec_slab_F0_le p (hε0 k) (hs k) (mk k) hn0 (b0k k) (Hk k) (scTest (nS k)) (a k) (τ k) (z k)
    (testChi_hasDerivAt (Bk k)) (testChi'_cont (Bk k)) (testChi_zero (Bk k))
    ((((nS k:ℝ)*εS k) • riseL (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k))⁻¹ 1) G)
    (fun i => scTest_nonneg _ i) hCL hBp.le hb00 hp0 hX hX' hpk decayB hx0 h00 hx0' h00'
  refine (hRF i him l r hr).trans ?_
  refine le_trans ?_ ((hY i him l hl).2.trans (le_max_left _ _))
  rw [hG1] at hx0 hx0' ⊢
  exact recF_mono_S0 zero_le_one hS0b i l

/-- **The coarse size of the summed test levels along the sequence.** -/
theorem slabSum_coarse_seq {ν : ℝ} (p : 0<ν) (nS MS : ℕ → ℕ) [∀ k,NeZero (MS k)] (εS : ℕ → ℝ)
    (hn : Tendsto nS atTop atTop) {aM : ℝ} (haM : 0<aM) (hM : ∀ k,aM*(nS k:ℝ) ≤ MS k)
    (hε0 : ∀ k,0 ≤ εS k) (hs : ∀ k,3*εS k<ν^4) (hε : Tendsto εS atTop (𝓝 0)) {ℓ : ℝ}
    (hnε : Tendsto (fun k => (nS k:ℝ)*εS k^2) atTop (𝓝 ℓ))
    {C0 : ℝ} (hC0 : 0 ≤ C0) (hco : Coarse nS (fun k => Tst (nS k)^C0))
    (ι : ℕ → Type) [hι : ∀ k,Fintype (ι k)] (a τ : ∀ k,ι k → ℝ) (z : ∀ k,ι k → ℤ × ℤ)
    (hdat : ∀ᶠ k in atTop,TstarProps ν C0 (nS k) (a k) (τ k) (z k)) :
    ∃ FS : ℕ → ℝ,Coarse nS FS ∧ (∀ k,0 ≤ FS k) ∧ ∀ᶠ k in atTop,
      ∀ G : Ten (SlabCoord (Site (nS k) (MS k))) 2,SlotSymmetric G.ofLp → ‖G‖=1 →
      ∀ i ≤ mTest (nS k),∀ r ∈ Icc 0 (testB (nS k)),
        ‖slabSum p (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k) (z k)
            (testChi (testB (nS k)))
            ((((nS k:ℝ)*εS k) • riseL (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k))⁻¹ 1) G)
            (Pstar (nS k)) i r‖+
          Real.sqrt (nS k)*‖cSum (j:=2*i+4) (energyDriftMatrix (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k)))ᵀ
            (slabSum p (hε0 k) (hs k) ((nS k:ℝ)*εS k^2) (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k) (z k)
            (testChi (testB (nS k)))
            ((((nS k:ℝ)*εS k) • riseL (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k))⁻¹ 1) G)
            (Pstar (nS k)) i r)‖ ≤ FS k := by
  obtain ⟨YS,hYc,hY0,hY⟩ := slab_coarse_seq p nS MS εS hn haM hM hε0 hs hε hnε hC0 hco ι a τ z hdat
  refine ⟨fun k => ((Pstar (nS k):ℝ)+1)*YS k,(coarse_Pstar1 hn).mul hn hYc,fun k => by
    have := hY0 k; positivity,?_⟩
  filter_upwards [hY] with k hk G hG hG1 i hi r hr
  unfold slabSum
  rw [map_sum]
  have h1 := norm_sum_le (range (Pstar (nS k)+1)) fun l => recSlab (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k))
    (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k))⁻¹ (εS k) ((nS k:ℝ)*εS k^2)
    (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k) (z k) (testChi (testB (nS k)))
    ((((nS k:ℝ)*εS k) • riseL (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k))⁻¹ 1) G) i l r
  have h2 := norm_sum_le (range (Pstar (nS k)+1)) fun l => cSum (j:=2*i+4)
    (energyDriftMatrix (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k)))ᵀ (recSlab (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k))
    (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k))⁻¹ (εS k) ((nS k:ℝ)*εS k^2)
    (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k) (z k) (testChi (testB (nS k)))
    ((((nS k:ℝ)*εS k) • riseL (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k))⁻¹ 1) G) i l r)
  have h3 : ∑ l ∈ range (Pstar (nS k)+1),(‖recSlab (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k))
    (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k))⁻¹ (εS k) ((nS k:ℝ)*εS k^2)
    (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k) (z k) (testChi (testB (nS k)))
    ((((nS k:ℝ)*εS k) • riseL (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k))⁻¹ 1) G) i l r‖+
      Real.sqrt (nS k)*‖cSum (j:=2*i+4) (energyDriftMatrix (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k)))ᵀ
        (recSlab (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k))
    (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k))⁻¹ (εS k) ((nS k:ℝ)*εS k^2)
    (Tst (nS k)^C0) (scTest (nS k)) (a k) (τ k) (z k) (testChi (testB (nS k)))
    ((((nS k:ℝ)*εS k) • riseL (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k))⁻¹ 1) G) i l r)‖) ≤
      ∑ l ∈ range (Pstar (nS k)+1),YS k :=
    sum_le_sum fun l hl => hk G hG hG1 i hi l (Nat.lt_succ_iff.1 (mem_range.1 hl)) r hr
  rw [sum_add_distrib,← mul_sum] at h3
  simp only [sum_const,card_range,nsmul_eq_mul] at h3
  push_cast at h3
  have hs0 : 0 ≤ Real.sqrt (nS k) := Real.sqrt_nonneg _
  refine le_trans (add_le_add h1 (mul_le_mul_of_nonneg_left h2 hs0)) ?_
  exact h3

end
end SlabHeat3D
