import SlabHeat3D.M4GrSlabTest
import SlabHeat3D.M4TestEnergy3
import SlabHeat3D.M4EnergyErr
import SlabHeat3D.M4SrcNegl

/-!
# M4: le:gr-sum for the test on one slab, with the inputs of the sequence

`gr_slab_test2` restates `gr_slab_test` with the error inputs written through quantities that do not
depend on the test `G` beyond `‖G‖=1`: the source size `‖S_0‖\le S_{0b}` (monotonicity, `M4MonoS0`),
the source term through `srcRemB` (`src_rem_le`), and the insertion bound `hPq` derived from
`ins_coarse` with `p_i=j_i(B_d+T^{-2})`, `q_i=`testRho (as in `test_energy3`).
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor Set EulerSum
open scoped BigOperators Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 8000000 in
/-- **le:gr-sum for the test on one slab, sequence inputs.** -/
theorem gr_slab_test2 {ν : ℝ} (hν : 0<ν) :
    ∃ K c Q κ τ₀ Q' Ds cl0 Ac κi τi Qi Bd' : ℝ,0 ≤ K ∧ 0<c ∧ 0 ≤ Q ∧ 0 ≤ κ ∧ 0<τ₀ ∧ 0 ≤ Q' ∧ 0 ≤ Ds ∧ 0<cl0 ∧ 0 ≤ Ac ∧ 0 ≤ κi ∧ 0<τi ∧ 0 ≤ Qi ∧ 0 ≤ Bd' ∧
    ∀ (n M : ℕ) [NeZero M] {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<ν^4),0<n →
    ∀ (dd : (SlabCoord (Site n M))) (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
    {χ χ' : ℝ → ℝ} (hχd : ∀ r,HasDerivAt χ (χ' r) r) (hχ' : Continuous χ') (hχ0 : χ 0=0)
    (G : Ten (SlabCoord (Site n M)) 2) (hG : SlotSymmetric G.ofLp) (hG1 : ‖G‖=1) (P m : ℕ)
    {C C1 B p Xχ' Tst Rd Cl κl μl μs κR Kr0 T Kt F η0 S0b : ℝ} {N R : ℕ}
    (hb0 : b0=n*ε^2) (hH : 0 ≤ H) (hτH : ∀ i,|τ i| ≤ H) (hsc : ∀ i,0 ≤ sc i) (hc1 : 0<C1)
    (hc : 0<C) (hB : 0 ≤ B) (hp : 0 ≤ p)
    (hP : ∀ i ≤ m,∀ v,‖grP (hartreeEnergyRoot n M hν zero_le_one hε hs) H a τ z (2*i+4) v‖ ≤ p*‖v‖)
    (hX : ∀ u ∈ Icc 0 B,|χ u| ≤ 1) (hX' : ∀ u ∈ Icc 0 B,|χ' u| ≤ Xχ') (hL : 0 ≤ Xχ')
    (hLip : ∀ r ∈ Icc 0 B,∀ u ∈ Icc 0 r,|χ u-χ r| ≤ Xχ'*(r-u))
    (hTst : ((m:ℝ)+2*P+3)*(n*B+2*H) ≤ Tst)
    (decay : ∀ u ∈ Icc (0:ℝ) Tst,positionMaximum (hartreeEnergyRoot n M hν zero_le_one hε hs) (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (decay1 : ∀ u ∈ Icc (0:ℝ) n,positionMaximum (hartreeEnergyRoot n M hν zero_le_one hε hs) (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ u≤C1*(1+u)^(-((7:ℝ)/6)))
    (hUB : Ustar n ≤ n*B) (hRd : 0<Rd) (hCl : 0 ≤ Cl) (hμl : 0<μl) (hκl : 0 ≤ κl)
    (hloc : ∀ t,0 ≤ t → ∀ (q : Bool) (l i : Site n M),|energyPositionRow (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ l ⬝ᵥ mflow (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs)) t (siteReadingRow (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ q i)| ≤
      Cl*Real.exp (t*κl)*Real.exp (-(μl*slabDistance l i)))
    (hμs : 0<μs) (hκR : 0 ≤ κR)
    (hΨ : CLoc (fromBlocks (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ 0 0 0) μs κR) (hΦ : CLoc (fromBlocks (hartreeEnergyRoot n M hν zero_le_one hε hs)ᵀ 0 0 1) μs κR)
    (hKr0 : 0 ≤ Kr0) (hKr : ∀ i' ≤ m,riseK n ν ε C B i' ≤ Kr0)
    (hT : 0 ≤ T) (hTU : T ≤ Ustar n) (hKt : (∫ t in T..Ustar n,‖kernel197 (hartreeEnergyRoot n M hν zero_le_one hε hs) t true‖) ≤ Kt)
    (hδ1 : (Ds*(1+T)^(-(1:ℝ)/6)+6*Kt/cl0+T^(-2:ℝ)/cl0)<1)
    (hw : ∀ i ≤ m,1/2 ≤ ((1-(Ds*(1+T)^(-(1:ℝ)/6)+6*Kt/cl0+T^(-2:ℝ)/cl0))/(1+(Ds*(1+T)^(-(1:ℝ)/6)+6*Kt/cl0+T^(-2:ℝ)/cl0)))^i)
    (hN : 2*N<n+1) (hM : 2*N<M)
    (happ : ∀ (s : Bool) (k : SlabWave),‖dT ν T k s-∑ i,(a i:ℂ)*Complex.exp (Complex.I*(τ i*(waveSign s*om ν k)))*
        (fourier (z i).1 k.2.1*fourier (z i).2 k.2.2)‖ ≤ T^(-2:ℝ))
    (hr1 : ∃ ρ : ι ≃ ι,∀ i,a (ρ i)=a i ∧ τ (ρ i)=τ i ∧ z (ρ i)=(-(z i).1,(z i).2))
    (hr2 : ∃ ρ : ι ≃ ι,∀ i,a (ρ i)=a i ∧ τ (ρ i)=τ i ∧ z (ρ i)=((z i).1,-(z i).2))
    (hS0b : ‖((((n:ℝ)*ε) • riseL (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ 1) G)‖ ≤ S0b)
    (hF : ∀ i ≤ m,facW i*∑ l ∈ range (P+1),recF n ν ε (coarseB (riseK n ν ε C B) (b0*p*B) (x00 n ν ε C B 1 1))
        (coarseB (riseK n ν ε C B) (b0*p*B) (x00 n ν ε C B Xχ' 1)) sc b0 p 1 S0b i l ≤ F)
    (hηr : ∀ i < m,b0*locErr3 ν ε K c Q T R N (2*i+4) n ((n:ℝ)^(-(1/8:ℝ))) F (cperB ν n (2*i+4) ε Ac F)+facW i*(F*∑ l ∈ range (P+1),
        descTestB ν n i l ε b0 B C p 1 Xχ' S0b 1 (∑ ν',|a ν'|) 1 (κR*1*κR) μs Rd Cl κl μl
          (2*((κR*1*κR)*(2*(1+1/μs))^3)) (mixedCost44 ν C) (1/ν) ‖(hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹‖ 0 Kr0 sc) ≤ η0)
    (hηi : ∀ i ≤ m,b0*(F*shiftErr3 ν ε κ τ₀ Q' H Bd' (∑ i,|a i|) R (2*i+4) n ((n:ℝ)^(-(1/8:ℝ))) F (cperB ν n (2*i+4) ε Ac F) T) ≤ η0)
    (hηs : srcRemB n b0 1 1 (srcK1 ν C) Xχ' 1 B (∑ m ∈ range P,(((1+3:ℕ):ℝ)*(∑ ν',|a ν'|))^(m+1)) ≤ η0)
    (hlast : ∀ i ≤ m,lastInsB b0 1
        (lastSrcC n b0 1 (wS 1 (κR*1*κR) μs 1) (srcK1 ν C1) (srcK1 ν C) Xχ' 1 B n)
        (6*((2*i+4:ℕ):ℝ)*(∫ s in (0)..Ustar n,kerG (2*((κR*1*κR)*(2*(1+1/μs))^3)) (mixedCost44 ν C1) ‖(hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹‖ 1 s))
        (∑ i' ∈ range i,∑ l ∈ range (P+1),descTestB ν n i' l ε b0 B C p 1 Xχ' S0b
          1 (∑ ν',|a ν'|) 1 (κR*1*κR) μs Rd Cl κl μl (2*((κR*1*κR)*(2*(1+1/μs))^3)) (mixedCost44 ν C) (1/ν)
          ‖(hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹‖ 0 Kr0 sc)
        (((2*i+4:ℕ):ℝ)*(Bd'+T^(-2:ℝ))) (testRho ν (2*i+4) n ε (∑ ν',|a ν'|) H Qi κi τi Bd' T F 0
          (cperB ν n (2*i+4) ε Ac F)) B i P ≤ 2*η0),
    (∀ r ∈ Icc 0 B,∑ i ∈ range (m+1),(‖scSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ 1) G) P i r‖^2+2*sc i*∫ u in (0)..r,‖scSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ 1) G) P i u‖^2) ≤
      4*((2*‖G‖*(abs b0*srcK ν C G*13))*(∫ u in (0)..r,χ u^2)+(m+1)*∫ u in (0)..r,3*η0)) ∧
    ∀ i,1 ≤ i → i ≤ m → sc i*(∫ u in (0)..B,‖scSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ 1) G) P i u‖^2)+
      (1-(Ds*(1+T)^(-(1:ℝ)/6)+6*Kt/cl0+T^(-2:ℝ)/cl0))*(∫ u in (0)..B,b0*inner ℝ (scSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ 1) G) P i u) (cSum (j:=2*i+4) (LamM (n:=n) (M:=M) ν) (scSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ 1) G) P i u))) ≤
      (1+(Ds*(1+T)^(-(1:ℝ)/6)+6*Kt/cl0+T^(-2:ℝ)/cl0))*(∫ u in (0)..B,b0*inner ℝ (scSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ 1) G) P (i-1) u) (cSum (j:=2*(i-1)+4) (LamM (n:=n) (M:=M) ν) (scSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ 1) G) P (i-1) u)))+
        ∫ u in (0)..B,3*η0 := by
  obtain ⟨K,c,Q,κ,τ₀,Q',Ds,cl0,Ac,hK,hc,hQ,hκ,hτ₀,hQ',hDs,hcl0,hAc,hcper,hco⟩ := gr_slab_test hν
  obtain ⟨κi,τi,Qi,hκi,hτi,hQi,hins⟩ := ins_coarse hν
  obtain ⟨Bd',hBd',hdT⟩ := dT_uniform hν
  refine ⟨K,c,Q,κ,τ₀,Q',Ds,cl0,Ac,κi,τi,Qi,Bd',hK,hc,hQ,hκ,hτ₀,hQ',hDs,hcl0,hAc,hκi,hτi,hQi,hBd',?_⟩
  intro n M _ ε hε hs hn dd b0 H sc ι _ a τ z χ χ' hχd hχ' hχ0 G hG hG1 P m C C1 B p Xχ' Tst Rd Cl κl μl μs
    κR Kr0 T Kt F η0 S0b N R hb0 hH hτH hsc hc1 hc hB hp hP hX hX' hL hLip hTst decay decay1 hUB hRd
    hCl hμl hκl hloc hμs hκR hΨ hΦ hKr0 hKr hT hTU hKt hδ1 hw hN hM happ hr1 hr2 hS0b hF hηr hηi hηs hlast
  set U := (hartreeEnergyRoot n M hν zero_le_one hε hs) with hUd
  set S0 := (((n:ℝ)*ε) • riseL U⁻¹ 1) G with hS0d
  have hnr : (0:ℝ)<n := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hUs : Ustar n ≤ n := Ustar_le_self hn1
  have hb00 : 0 ≤ b0 := by rw [hb0]; positivity
  have hχc : Continuous χ := continuous_iff_continuousAt.2 fun r => (hχd r).continuousAt
  have hS00 : 0 ≤ ‖S0‖ := norm_nonneg _
  have hrS : 0 ≤ rootShiftC ν ε := by unfold rootShiftC; positivity
  have hsa : 0 ≤ ∑ ν',|a ν'| := sum_nonneg fun _ _ => abs_nonneg _
  have hT2 : 0 ≤ T^(-2:ℝ) := Real.rpow_nonneg hT _
  have hδn : (0:ℝ) < (n:ℝ)^(-(1/8:ℝ)) := Real.rpow_pos_of_pos hnr _
  have hnB : (n:ℝ)*B ≤ Tst := by
    have : (0:ℝ) ≤ ((m:ℝ)+2*P+2)*(n*B+2*H) := by positivity
    nlinarith
  have decayB : ∀ u ∈ Icc (0:ℝ) (n*B),positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)) :=
    fun u hu => decay u ⟨hu.1,hu.2.trans hnB⟩
  -- the sizes with `‖S_0‖`
  set X0 := x00 n ν ε C B 1 ‖G‖
  set X0' := x00 n ν ε C B Xχ' ‖G‖
  have hx0 : 0 ≤ X0 := by simp only [X0]; unfold x00; positivity
  have hx0' : 0 ≤ X0' := by simp only [X0']; unfold x00; positivity
  set Bc := coarseB (riseK n ν ε C B) (b0*p*B) X0
  set Bc' := coarseB (riseK n ν ε C B) (b0*p*B) X0'
  have hBc : ∀ i l,0 ≤ Bc i l := coarseB_nonneg (fun i => riseK_nonneg _ _ _ _ _ i) (by positivity) hx0
  have hBc' : ∀ i l,0 ≤ Bc' i l := coarseB_nonneg (fun i => riseK_nonneg _ _ _ _ _ i) (by positivity) hx0'
  have hrecF0 : ∀ S0n,0 ≤ S0n → ∀ i l,0 ≤ recF n ν ε Bc Bc' sc b0 p 1 S0n i l := fun S0n h i l =>
    recF_nonneg hBc hBc' hb00 hp (mul_nonneg zero_le_one h) i l
  have hFo : ∀ i ≤ m,facW i*∑ l ∈ range (P+1),recF n ν ε Bc Bc' sc b0 p 1 ‖S0‖ i l ≤ F := by
    intro i hi
    refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum fun l _ => recF_mono_S0 zero_le_one hS0b i l) (facW_pos i).le) ?_
    have := hF i hi
    simp only [Bc,Bc',X0,X0',hG1]; exact this
  have hF0 : 0 ≤ F := le_trans (mul_nonneg (facW_pos 0).le (sum_nonneg fun l _ => hrecF0 _ hS00 0 l))
    (hFo 0 (Nat.zero_le _))
  have h00 := rec00_rise hν hε hs hn b0 H sc a τ z hχc G (hsc 0) hc hB hX decayB
  have h00' := rec00_rise hν hε hs hn b0 H sc a τ z hχ' G (hsc 0) hc hB hX' decayB
  have hRF := rec_slab_F0_le hν hε hs m hn b0 H sc a τ z hχd hχ' hχ0 S0 hsc hc hB hb00 hp hX hX' hP decayB
    hx0 h00 hx0' h00'
  have hZF : ∀ r ∈ Icc 0 B,∀ i ≤ m,∀ l ≤ P,‖recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l r‖+
      Real.sqrt n*‖cSum (energyDriftMatrix U)ᵀ (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l r)‖ ≤ F := by
    intro r hr i hi l hl
    refine (hRF i hi l r hr).trans ?_
    have h1 := single_le_sum (f:=fun l' => recF n ν ε Bc Bc' sc b0 p 1 ‖S0‖ i l')
      (fun l' _ => hrecF0 _ hS00 i l') (mem_range.2 (Nat.lt_succ_of_le hl))
    have h2 := le_mul_of_one_le_left (sum_nonneg fun l' (_ : l' ∈ range (P+1)) => hrecF0 _ hS00 i l')
      (one_le_facW i)
    exact h1.trans (h2.trans (hFo i hi))
  -- the insertion bound
  set qf : ℕ → ℝ := fun i => testRho ν (2*i+4) n ε (∑ ν',|a ν'|) H Qi κi τi Bd' T F 0 (cperB ν n (2*i+4) ε Ac F)
    with hqfd
  have hlay : ∀ j,0 ≤ layerB ν ε n ((n:ℝ)^(-(1/8:ℝ))) j F := fun j => Real.sqrt_nonneg _
  have hq0 : ∀ i,0 ≤ qf i := by
    intro i
    have := rhoB_nonneg (j:=2*i+4) (sa:=∑ ν',|a ν'|) (rC:=rootShiftC ν ε) (Q:=Qi) (κ:=κi) (τ₀:=τi)
      (R:=(rgCut H κi τi n:ℝ)) (mL:=layerB ν ε n ((n:ℝ)^(-(1/8:ℝ))) (2*i+4) (F+Real.sqrt n*0)) (Bd:=Bd') (T:=T)
      (Cp:=cperB ν n (2*i+4) ε Ac F) (F:=F) hsa hrS hQi hH hF0 (Real.sqrt_nonneg _) hBd' hT
      (cperB_nonneg hν hε hAc hF0) (Nat.cast_nonneg _)
    simp only [qf,testRho]; positivity
  have hPq : ∀ i ≤ m,∀ r ∈ Icc 0 B,∀ i' ≤ i,∀ l ≤ P,
      ‖grP U H a τ z (2*i'+4) (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i' l r)‖ ≤
        ((2*i+4:ℕ):ℝ)*(Bd'+T^(-2:ℝ))*‖recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i' l r‖+qf i := by
    intro i hi r' hr' i' hi' l hl
    set Z := recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i' l r'
    have hZ := hZF r' hr' i' (hi'.trans hi) l hl
    have hZn : ‖Z‖ ≤ F := by
      have := mul_nonneg (Real.sqrt_nonneg (n:ℝ)) (norm_nonneg (cSum (energyDriftMatrix U)ᵀ Z)); linarith
    have hI := hins n M hε hs hn hT a τ z happ hr1 hr2 (hdT T hT) hH hτH (rgCut H κi τi n) (2*i'+4) hδn Z hZ
    have hCp := hcper n M hn hε hs Z hδn hZ
    have hjj : 2*i'+4 ≤ 2*i+4 := by omega
    have hj : (((2*i'+4:ℕ)):ℝ) ≤ ((2*i+4:ℕ):ℝ) := by exact_mod_cast hjj
    have em : ((2*i'+4:ℕ):ℝ)*(∑ i,|a i|)*(((2*i'+4:ℕ):ℝ)*((rootShiftC ν ε+Qi*Real.exp (2*H*κi)*
        Real.exp (-τi*(rgCut H κi τi n:ℝ)))*(2*H)*‖Z‖+2*(2*(rgCut H κi τi n:ℝ)+2)*
        layerB ν ε n ((n:ℝ)^(-(1/8:ℝ))) (2*i'+4) F))+(((2*i'+4:ℕ):ℝ)*(Bd'+T^(-2:ℝ))*H*‖cSum (perGen ν n M) Z‖)=
        rhoB (2*i'+4) (∑ ν',|a ν'|) H (rootShiftC ν ε) Qi κi τi (rgCut H κi τi n)
          (layerB ν ε n ((n:ℝ)^(-(1/8:ℝ))) (2*i'+4) F) Bd' T ‖cSum (perGen ν n M) Z‖ ‖Z‖ := by
      unfold rhoB; ring
    have r1 := rhoB_mono (j:=2*i'+4) (sa:=∑ ν',|a ν'|) (H:=H) (rC:=rootShiftC ν ε) (Q:=Qi) (κ:=κi) (τ₀:=τi)
      (R:=(rgCut H κi τi n:ℝ)) (Bd:=Bd') (T:=T) hsa hrS hQi hH (Nat.cast_nonneg _) hBd' hT
      (le_refl (layerB ν ε n ((n:ℝ)^(-(1/8:ℝ))) (2*i'+4) F))
      (hCp.trans (cperB_mono_j hν hε hAc hF0 hjj)) hZn
    have r2 := rhoB_mono_j (sa:=∑ ν',|a ν'|) (H:=H) (rC:=rootShiftC ν ε) (Q:=Qi) (κ:=κi) (τ₀:=τi)
      (R:=(rgCut H κi τi n:ℝ)) (mL:=layerB ν ε n ((n:ℝ)^(-(1/8:ℝ))) (2*i'+4) F) (Bd:=Bd') (T:=T)
      (Cp:=cperB ν n (2*i+4) ε Ac F) (F:=F) hsa hrS hQi hH (Nat.cast_nonneg _) hBd' hT hF0 (hlay _)
      (cperB_nonneg hν hε hAc hF0) hjj
    have r3 := rhoB_mono (j:=2*i+4) (sa:=∑ ν',|a ν'|) (H:=H) (rC:=rootShiftC ν ε) (Q:=Qi) (κ:=κi) (τ₀:=τi)
      (R:=(rgCut H κi τi n:ℝ)) (Bd:=Bd') (T:=T) hsa hrS hQi hH (Nat.cast_nonneg _) hBd' hT
      (layerB_mono_j (n:=n) (δ:=(n:ℝ)^(-(1/8:ℝ))) hδn.le hrS hF0 hjj) (le_refl (cperB ν n (2*i+4) ε Ac F)) (le_refl F)
    have eq : qf i=rhoB (2*i+4) (∑ ν',|a ν'|) H (rootShiftC ν ε) Qi κi τi (rgCut H κi τi n)
          (layerB ν ε n ((n:ℝ)^(-(1/8:ℝ))) (2*i+4) F) Bd' T (cperB ν n (2*i+4) ε Ac F) F := by
      simp only [qf]; unfold testRho; rw [mul_zero,add_zero]
    have t1 : ((2*i'+4:ℕ):ℝ)*Bd'*‖Z‖ ≤ ((2*i+4:ℕ):ℝ)*Bd'*‖Z‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hj hBd') (norm_nonneg _)
    have t2 : ((2*i'+4:ℕ):ℝ)*T^(-2:ℝ)*‖Z‖ ≤ ((2*i+4:ℕ):ℝ)*T^(-2:ℝ)*‖Z‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hj hT2) (norm_nonneg _)
    rw [eq]
    rw [show ((2*i'+4:ℕ):ℝ)*Bd'*‖Z‖+(((2*i'+4:ℕ):ℝ)*(∑ i,|a i|)*(((2*i'+4:ℕ):ℝ)*((rootShiftC ν ε+Qi*Real.exp (2*H*κi)*
        Real.exp (-τi*(rgCut H κi τi n:ℝ)))*(2*H)*‖Z‖+2*(2*(rgCut H κi τi n:ℝ)+2)*
        layerB ν ε n ((n:ℝ)^(-(1/8:ℝ))) (2*i'+4) F))+(((2*i'+4:ℕ):ℝ)*(Bd'+T^(-2:ℝ))*H*‖cSum (perGen ν n M) Z‖+
        ((2*i'+4:ℕ):ℝ)*T^(-2:ℝ)*‖Z‖))=((2*i'+4:ℕ):ℝ)*Bd'*‖Z‖+
        (((2*i'+4:ℕ):ℝ)*(∑ i,|a i|)*(((2*i'+4:ℕ):ℝ)*((rootShiftC ν ε+Qi*Real.exp (2*H*κi)*
        Real.exp (-τi*(rgCut H κi τi n:ℝ)))*(2*H)*‖Z‖+2*(2*(rgCut H κi τi n:ℝ)+2)*
        layerB ν ε n ((n:ℝ)^(-(1/8:ℝ))) (2*i'+4) F))+(((2*i'+4:ℕ):ℝ)*(Bd'+T^(-2:ℝ))*H*‖cSum (perGen ν n M) Z‖))+
        ((2*i'+4:ℕ):ℝ)*T^(-2:ℝ)*‖Z‖ by ring,em] at hI
    have t3 : ((2*i+4:ℕ):ℝ)*(Bd'+T^(-2:ℝ))*‖Z‖=((2*i+4:ℕ):ℝ)*Bd'*‖Z‖+((2*i+4:ℕ):ℝ)*T^(-2:ℝ)*‖Z‖ := by ring
    linarith
  -- the level errors with `‖S_0‖`
  have hmcC : 0 ≤ mixedCost44 ν C := (mixed_cost_pos hc).le
  have hC10 : 0 ≤ κR*1*κR := by positivity
  have hLk1 : 0 ≤ 2*((κR*1*κR)*(2*(1+1/μs))^3) := by positivity
  have hdm : ∀ i l,descTestB ν n i l ε b0 B C p 1 Xχ' ‖S0‖ ‖G‖ (∑ ν',|a ν'|) 1 (κR*1*κR) μs Rd Cl κl μl
      (2*((κR*1*κR)*(2*(1+1/μs))^3)) (mixedCost44 ν C) (1/ν) ‖(U)⁻¹‖ 0 Kr0 sc ≤
      descTestB ν n i l ε b0 B C p 1 Xχ' S0b 1 (∑ ν',|a ν'|) 1 (κR*1*κR) μs Rd Cl κl μl
      (2*((κR*1*κR)*(2*(1+1/μs))^3)) (mixedCost44 ν C) (1/ν) ‖(U)⁻¹‖ 0 Kr0 sc := fun i l => by
    rw [hG1]
    exact descTestB_mono_S0 ν n i l sc hε hb00 hB hc hp zero_le_one hL zero_le_one zero_le_one hLk1 hmcC hKr0 hC10
      hμs hS00 hS0b
  have hd0 : ∀ i l,0 ≤ descTestB ν n i l ε b0 B C p 1 Xχ' ‖S0‖ ‖G‖ (∑ ν',|a ν'|) 1 (κR*1*κR) μs Rd Cl κl μl
      (2*((κR*1*κR)*(2*(1+1/μs))^3)) (mixedCost44 ν C) (1/ν) ‖(U)⁻¹‖ 0 Kr0 sc := fun i l =>
    descTestB_nonneg ν n i l (sc:=sc) hε hb00 hB hc hp zero_le_one hL hS00 (norm_nonneg _) hsa zero_le_one hC10 hμs
      hRd.le hCl hμl hLk1 hmcC (norm_nonneg _) le_rfl hKr0 hsc hUB
  have hηr' : ∀ i < m,b0*locErr3 ν ε K c Q T R N (2*i+4) n ((n:ℝ)^(-(1/8:ℝ))) F (cperB ν n (2*i+4) ε Ac F)+facW i*(F*∑ l ∈ range (P+1),
      descTestB ν n i l ε b0 B C p 1 Xχ' ‖S0‖ ‖G‖ (∑ ν',|a ν'|) 1 (κR*1*κR) μs Rd Cl κl μl
        (2*((κR*1*κR)*(2*(1+1/μs))^3)) (mixedCost44 ν C) (1/ν) ‖(U)⁻¹‖ 0 Kr0 sc) ≤ η0 := by
    intro i hi
    refine le_trans ?_ (hηr i hi)
    have hs := sum_le_sum fun l (_ : l ∈ range (P+1)) => hdm i l
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hF0) (facW_pos i).le
    linarith
  have hηs' : ∀ r ∈ Icc 0 B,abs (χ r)*srcSmall ν C G b0 r Xχ' 1 P (∑ ν',|a ν'|) ≤ η0 := by
    intro r hr
    refine le_trans ?_ hηs
    have hK1 : 0 ≤ srcK1 ν C := srcK1_nonneg ν hc
    have h := src_rem_le (n:=n) (b0:=b0) (G:=1) (w:=1) (K:=srcK1 ν C) (L:=Xχ') (Cχ:=1) (B:=B)
      (Sg:=∑ m ∈ range P,(((1+3:ℕ):ℝ)*(∑ ν',|a ν'|))^(m+1)) (r:=r) (χr:=χ r) hb00 zero_le_one zero_le_one hK1 hL
      (sum_nonneg fun _ _ => by positivity) hr.1 hr.2 (hX r hr)
    refine le_trans (le_of_eq ?_) h
    unfold srcSmall; rw [hG1,srcK_one hG1,← sum_mul]; ring
  have hlast' : ∀ i ≤ m,lastInsB b0 1
      (lastSrcC n b0 ‖G‖ (wS 1 (κR*1*κR) μs 1) (srcK ν C1 G) (srcK ν C G) Xχ' 1 B n)
      (6*((2*i+4:ℕ):ℝ)*(∫ s in (0)..Ustar n,kerG (2*((κR*1*κR)*(2*(1+1/μs))^3)) (mixedCost44 ν C1) ‖(U)⁻¹‖ 1 s))
      (∑ i' ∈ range i,∑ l ∈ range (P+1),descTestB ν n i' l ε b0 B C p 1 Xχ' ‖S0‖
        ‖G‖ (∑ ν',|a ν'|) 1 (κR*1*κR) μs Rd Cl κl μl (2*((κR*1*κR)*(2*(1+1/μs))^3)) (mixedCost44 ν C) (1/ν)
        ‖(U)⁻¹‖ 0 Kr0 sc)
      (((2*i+4:ℕ):ℝ)*(Bd'+T^(-2:ℝ))) (qf i) B i P ≤ 2*η0 := by
    intro i hi
    have hγ0 : 0 ≤ 6*((2*i+4:ℕ):ℝ)*(∫ s in (0)..Ustar n,kerG (2*((κR*1*κR)*(2*(1+1/μs))^3)) (mixedCost44 ν C1)
        ‖(U)⁻¹‖ 1 s) := by
      have hU0 : 0 ≤ Ustar n := by unfold Ustar; positivity
      have : 0 ≤ ∫ s in (0)..Ustar n,kerG (2*((κR*1*κR)*(2*(1+1/μs))^3)) (mixedCost44 ν C1) ‖(U)⁻¹‖ 1 s :=
        intervalIntegral.integral_nonneg hU0 fun s _ => kerG_nonneg hLk1 (mixed_cost_pos hc1).le s
      positivity
    refine le_trans ?_ (hlast i hi)
    rw [show lastSrcC n b0 ‖G‖ (wS 1 (κR*1*κR) μs 1) (srcK ν C1 G) (srcK ν C G) Xχ' 1 B n=
      lastSrcC n b0 1 (wS 1 (κR*1*κR) μs 1) (srcK1 ν C1) (srcK1 ν C) Xχ' 1 B n by rw [hG1,srcK_one hG1,srcK_one hG1]]
    exact lastInsB_mono_E hb00 zero_le_one hγ0 (mul_nonneg (Nat.cast_nonneg _) (add_nonneg hBd' hT2)) (hq0 i) hB
      (sum_nonneg fun i' _ => sum_nonneg fun l _ => hd0 i' l)
      (sum_le_sum fun i' _ => sum_le_sum fun l _ => hdm i' l)
  have hFo' : ∀ i ≤ m,facW i*∑ l ∈ range (P+1),recF n ν ε (coarseB (riseK n ν ε C B) (b0*p*B) (x00 n ν ε C B 1 ‖G‖))
      (coarseB (riseK n ν ε C B) (b0*p*B) (x00 n ν ε C B Xχ' ‖G‖)) sc b0 p 1 ‖S0‖ i l ≤ F := hFo
  exact hco n M hε hs hn dd b0 H sc a τ z hχd hχ' hχ0 G hG P m (fun i => ((2*i+4:ℕ):ℝ)*(Bd'+T^(-2:ℝ))) qf
    hb0 hH hτH hsc hc1 hnr.le hc hB hp (fun i => mul_nonneg (Nat.cast_nonneg _) (add_nonneg hBd' hT2)) hq0 hP hX hX' hL
    hLip hTst decay le_rfl decay1 hUB hUs hRd hCl hμl hκl hloc hμs hκR hΨ hΦ hKr0 hKr hPq hT hTU hKt hδ1 hw hN hM hδn
    happ hr1 hr2 (hdT T hT) hFo' hηr' hηi hηs' hlast'

end
end SlabHeat3D
