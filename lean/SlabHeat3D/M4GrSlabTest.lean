import SlabHeat3D.M4SumCoarse3
import SlabHeat3D.M4TestRemNegl
import SlabHeat3D.M4RetIdent
import SlabHeat3D.M4LastInsSlab
import SlabHeat3D.M4DescNonneg
import SlabHeat3D.M4RetPj

/-!
# M4: le:gr-sum for the test on one slab

pr:dir-energy uses le:gr-sum level by level for `i>k`. Here `gr_sum_slab_coarse2` is fed at one slab
with the inputs of the test recursion: the coarse size `F` of the summed rescaled tensors (`rec_slab_F0_le`,
`scSum_F`), the plain descent with the cut `U_*` (`desc_test_pt` at the weight `1`, `retG_one_eq`) and the
last insertion (`last_ins_slab` at `W=1`). The remaining errors (`locErr3`, `shiftErr3`, `srcSmall`, the
descent and the last insertion) are bounded by one number `η_0` (`gr_slab_test`).
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor Set EulerSum
open scoped BigOperators Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 8000000 in
/-- **le:gr-sum for the test on one slab.** -/
theorem gr_slab_test {ν : ℝ} (hν : 0<ν) :
    ∃ K c Q κ τ₀ Q' Ds cl0 Ac : ℝ,0 ≤ K ∧ 0<c ∧ 0 ≤ Q ∧ 0 ≤ κ ∧ 0<τ₀ ∧ 0 ≤ Q' ∧ 0 ≤ Ds ∧ 0<cl0 ∧ 0 ≤ Ac ∧
    (∀ (n M : ℕ) [NeZero M],0<n → ∀ {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<ν^4) {j : ℕ}
      (Z : Ten (SlabCoord (Site n M)) j) {F δ : ℝ},0<δ →
      ‖Z‖+Real.sqrt n*‖cSum (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ Z‖ ≤ F →
      ‖cSum (perGen ν n M) Z‖ ≤ F/Real.sqrt n+j*rootShiftC ν ε*F+j*(Ac*layerB ν ε n δ j F)+
        Real.sqrt j*Real.sqrt (F*(F/Real.sqrt n))) ∧
    ∀ (n M : ℕ) [NeZero M] {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<ν^4),0<n →
    ∀ (dd : (SlabCoord (Site n M))) (b0 H : ℝ) (sc : ℕ → ℝ) {ι : Type} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ)
    {χ χ' : ℝ → ℝ} (hχd : ∀ r,HasDerivAt χ (χ' r) r) (hχ' : Continuous χ') (hχ0 : χ 0=0)
    (G : Ten (SlabCoord (Site n M)) 2) (hG : SlotSymmetric G.ofLp) (P m : ℕ) (pq q : ℕ → ℝ)
    {C C1 N1 Tst1 B p Xχ Xχ' Lχ Tst Rd Cl κl μl μs κR Kr0 T Kt F η0 Bd δl : ℝ} {N R : ℕ}
    (hb0 : b0=n*ε^2) (hH : 0 ≤ H) (hτH : ∀ i,|τ i| ≤ H) (hsc : ∀ i,0 ≤ sc i) (hc1 : 0<C1) (hN1 : 0 ≤ N1)
    (hc : 0<C) (hB : 0 ≤ B) (hp : 0 ≤ p) (hpq : ∀ i,0 ≤ pq i) (hq : ∀ i,0 ≤ q i)
    (hP : ∀ i ≤ m,∀ v,‖grP (hartreeEnergyRoot n M hν zero_le_one hε hs) H a τ z (2*i+4) v‖ ≤ p*‖v‖)
    (hX : ∀ u ∈ Icc 0 B,|χ u| ≤ Xχ) (hX' : ∀ u ∈ Icc 0 B,|χ' u| ≤ Xχ') (hL : 0 ≤ Lχ)
    (hLip : ∀ r ∈ Icc 0 B,∀ u ∈ Icc 0 r,|χ u-χ r| ≤ Lχ*(r-u))
    (hTst : ((m:ℝ)+2*P+3)*(n*B+2*H) ≤ Tst)
    (decay : ∀ u ∈ Icc (0:ℝ) Tst,positionMaximum (hartreeEnergyRoot n M hν zero_le_one hε hs) (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (hTst1 : N1 ≤ Tst1) (decay1 : ∀ u ∈ Icc (0:ℝ) Tst1,positionMaximum (hartreeEnergyRoot n M hν zero_le_one hε hs) (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ u≤C1*(1+u)^(-((7:ℝ)/6)))
    (hUB : Ustar n ≤ n*B) (hU1 : Ustar n ≤ Tst1) (hRd : 0<Rd) (hCl : 0 ≤ Cl) (hμl : 0<μl) (hκl : 0 ≤ κl)
    (hloc : ∀ t,0 ≤ t → ∀ (q : Bool) (l i : Site n M),|energyPositionRow (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ l ⬝ᵥ mflow (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs)) t (siteReadingRow (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ q i)| ≤
      Cl*Real.exp (t*κl)*Real.exp (-(μl*slabDistance l i)))
    (hμs : 0<μs) (hκR : 0 ≤ κR)
    (hΨ : CLoc (fromBlocks (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ 0 0 0) μs κR) (hΦ : CLoc (fromBlocks (hartreeEnergyRoot n M hν zero_le_one hε hs)ᵀ 0 0 1) μs κR)
    (hKr0 : 0 ≤ Kr0) (hKr : ∀ i' ≤ m,riseK n ν ε C B i' ≤ Kr0)
    (hPq : ∀ i ≤ m,∀ r ∈ Icc 0 B,∀ i' ≤ i,∀ l ≤ P,‖grP (hartreeEnergyRoot n M hν zero_le_one hε hs) H a τ z (2*i'+4) (recSlab (hartreeEnergyRoot n M hν zero_le_one hε hs) (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ ε b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ 1) G) i' l r)‖ ≤
        pq i*‖recSlab (hartreeEnergyRoot n M hν zero_le_one hε hs) (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ ε b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ 1) G) i' l r‖+q i)
    (hT : 0 ≤ T) (hTU : T ≤ Ustar n) (hKt : (∫ t in T..Ustar n,‖kernel197 (hartreeEnergyRoot n M hν zero_le_one hε hs) t true‖) ≤ Kt)
    (hδ1 : (Ds*(1+T)^(-(1:ℝ)/6)+6*Kt/cl0+T^(-2:ℝ)/cl0)<1)
    (hw : ∀ i ≤ m,1/2 ≤ ((1-(Ds*(1+T)^(-(1:ℝ)/6)+6*Kt/cl0+T^(-2:ℝ)/cl0))/(1+(Ds*(1+T)^(-(1:ℝ)/6)+6*Kt/cl0+T^(-2:ℝ)/cl0)))^i)
    (hN : 2*N<n+1) (hM : 2*N<M) (hδl : 0<δl)
    (happ : ∀ (s : Bool) (k : SlabWave),‖dT ν T k s-∑ i,(a i:ℂ)*Complex.exp (Complex.I*(τ i*(waveSign s*om ν k)))*
        (fourier (z i).1 k.2.1*fourier (z i).2 k.2.2)‖ ≤ T^(-2:ℝ))
    (hr1 : ∃ ρ : ι ≃ ι,∀ i,a (ρ i)=a i ∧ τ (ρ i)=τ i ∧ z (ρ i)=(-(z i).1,(z i).2))
    (hr2 : ∃ ρ : ι ≃ ι,∀ i,a (ρ i)=a i ∧ τ (ρ i)=τ i ∧ z (ρ i)=((z i).1,-(z i).2))
    (hBd : ∀ k s,‖dT ν T k s‖ ≤ Bd)
    (hF : ∀ i ≤ m,facW i*∑ l ∈ range (P+1),recF n ν ε (coarseB (riseK n ν ε C B) (b0*p*B) (x00 n ν ε C B Xχ ‖G‖))
        (coarseB (riseK n ν ε C B) (b0*p*B) (x00 n ν ε C B Xχ' ‖G‖)) sc b0 p Xχ ‖((((n:ℝ)*ε) • riseL (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ 1) G)‖ i l ≤ F)
    (hηr : ∀ i < m,b0*locErr3 ν ε K c Q T R N (2*i+4) n δl F (cperB ν n (2*i+4) ε Ac F)+facW i*(F*∑ l ∈ range (P+1),
        descTestB ν n i l ε b0 B C p Xχ Xχ' ‖((((n:ℝ)*ε) • riseL (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ 1) G)‖ ‖G‖ (∑ ν',|a ν'|) 1 (κR*1*κR) μs Rd Cl κl μl
          (2*((κR*1*κR)*(2*(1+1/μs))^3)) (mixedCost44 ν C) (1/ν) ‖(hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹‖ 0 Kr0 sc) ≤ η0)
    (hηi : ∀ i ≤ m,b0*(F*shiftErr3 ν ε κ τ₀ Q' H Bd (∑ i,|a i|) R (2*i+4) n δl F (cperB ν n (2*i+4) ε Ac F) T) ≤ η0)
    (hηs : ∀ r ∈ Icc 0 B,abs (χ r)*srcSmall ν C G b0 r Lχ Xχ P (∑ ν',|a ν'|) ≤ η0)
    (hlast : ∀ i ≤ m,lastInsB b0 1
        (lastSrcC n b0 ‖G‖ (wS 1 (κR*1*κR) μs 1) (srcK ν C1 G) (srcK ν C G) Lχ Xχ B N1)
        (6*((2*i+4:ℕ):ℝ)*(∫ s in (0)..Ustar n,kerG (2*((κR*1*κR)*(2*(1+1/μs))^3)) (mixedCost44 ν C1) ‖(hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹‖ 1 s))
        (∑ i' ∈ range i,∑ l ∈ range (P+1),descTestB ν n i' l ε b0 B C p Xχ Xχ' ‖((((n:ℝ)*ε) • riseL (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ 1) G)‖
          ‖G‖ (∑ ν',|a ν'|) 1 (κR*1*κR) μs Rd Cl κl μl (2*((κR*1*κR)*(2*(1+1/μs))^3)) (mixedCost44 ν C) (1/ν)
          ‖(hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹‖ 0 Kr0 sc)
        (pq i) (q i) B i P ≤ 2*η0),
    (∀ r ∈ Icc 0 B,∑ i ∈ range (m+1),(‖scSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ 1) G) P i r‖^2+2*sc i*∫ u in (0)..r,‖scSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ 1) G) P i u‖^2) ≤
      4*((2*‖G‖*(abs b0*srcK ν C G*13))*(∫ u in (0)..r,χ u^2)+(m+1)*∫ u in (0)..r,3*η0)) ∧
    ∀ i,1 ≤ i → i ≤ m → sc i*(∫ u in (0)..B,‖scSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ 1) G) P i u‖^2)+
      (1-(Ds*(1+T)^(-(1:ℝ)/6)+6*Kt/cl0+T^(-2:ℝ)/cl0))*(∫ u in (0)..B,b0*inner ℝ (scSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ 1) G) P i u) (cSum (j:=2*i+4) (LamM (n:=n) (M:=M) ν) (scSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ 1) G) P i u))) ≤
      (1+(Ds*(1+T)^(-(1:ℝ)/6)+6*Kt/cl0+T^(-2:ℝ)/cl0))*(∫ u in (0)..B,b0*inner ℝ (scSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ 1) G) P (i-1) u) (cSum (j:=2*(i-1)+4) (LamM (n:=n) (M:=M) ν) (scSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ 1) G) P (i-1) u)))+
        ∫ u in (0)..B,3*η0 := by
  obtain ⟨K,c,Q,κ,τ₀,Q',Ds,cl0,hK,hc,hQ,hκ,hτ₀,hQ',hDs,hcl0,hco⟩ := gr_sum_slab_coarse3 hν
  obtain ⟨Ac,hAc,hcper⟩ := cper_le hν
  refine ⟨K,c,Q,κ,τ₀,Q',Ds,cl0,Ac,hK,hc,hQ,hκ,hτ₀,hQ',hDs,hcl0,hAc,fun n M _ hn ε hε hs j Z F δ hδ hZ => hcper n M hn hε hs Z hδ hZ,?_⟩
  intro n M _ ε hε hs hn dd b0 H sc ι _ a τ z χ χ' hχd hχ' hχ0 G hG P m pq q C C1 N1 Tst1 B p Xχ Xχ' Lχ Tst Rd Cl κl μl μs
    κR Kr0 T Kt F η0 Bd δl N R hb0 hH hτH hsc hc1 hN1 hc hB hp hpq hq hP hX hX' hL hLip hTst decay hTst1 decay1 hUB hU1 hRd
    hCl hμl hκl hloc hμs hκR hΨ hΦ hKr0 hKr hPq hT hTU hKt hδ1 hw hN hM hδl happ hr1 hr2 hBd hF hηr hηi hηs hlast
  set U := (hartreeEnergyRoot n M hν zero_le_one hε hs) with hUd
  set S0 := (((n:ℝ)*ε) • riseL U⁻¹ 1) G with hS0d
  have hnr : (0:ℝ)<n := by exact_mod_cast hn
  have hb00 : 0 ≤ b0 := by rw [hb0]; positivity
  have hχc : Continuous χ := continuous_iff_continuousAt.2 fun r => (hχd r).continuousAt
  have hUi : ‖(U)⁻¹‖ ≤ 1/ν := hinv_norm hν hε hs
  have hXχ : 0 ≤ Xχ := (abs_nonneg _).trans (hX 0 ⟨le_rfl,hB⟩)
  have hXχ' : 0 ≤ Xχ' := (abs_nonneg _).trans (hX' 0 ⟨le_rfl,hB⟩)
  have hnB0 : 0 ≤ (n:ℝ)*B+2*H := by positivity
  have hnB : (n:ℝ)*B ≤ Tst := by
    have : (0:ℝ) ≤ ((m:ℝ)+2*P+2)*(n*B+2*H) := by positivity
    nlinarith
  have decayB : ∀ u ∈ Icc (0:ℝ) (n*B),positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)) :=
    fun u hu => decay u ⟨hu.1,hu.2.trans hnB⟩
  -- the coarse size of the summed tensors
  have hx0 : 0 ≤ x00 n ν ε C B Xχ ‖G‖ := by unfold x00; positivity
  have hx0' : 0 ≤ x00 n ν ε C B Xχ' ‖G‖ := by unfold x00; positivity
  have h00 := rec00_rise hν hε hs hn b0 H sc a τ z hχc G (hsc 0) hc hB hX decayB
  have h00' := rec00_rise hν hε hs hn b0 H sc a τ z hχ' G (hsc 0) hc hB hX' decayB
  have hRF := rec_slab_F0_le hν hε hs m hn b0 H sc a τ z hχd hχ' hχ0 S0 hsc hc hB hb00 hp hX hX' hP decayB
    hx0 h00 hx0' h00'
  have hFs : ∀ r ∈ Icc 0 B,∀ i ≤ m,‖scSum hν hε hs b0 H sc a τ z χ S0 P i r‖+
      Real.sqrt n*‖cSum (j:=2*i+4) (energyDriftMatrix U)ᵀ (scSum hν hε hs b0 H sc a τ z χ S0 P i r)‖ ≤ F :=
    fun r hr i hi => (scSum_F hν hε hs (fun l => hRF i hi l r hr)).trans (hF i hi)
  have hZF : ∀ r ∈ Icc 0 B,∀ i ≤ m,‖scSum hν hε hs b0 H sc a τ z χ S0 P i r‖ ≤ F := fun r hr i hi =>
    le_trans (le_add_of_nonneg_right (by positivity)) (hFs r hr i hi)
  -- the plain descent with the cut `U_*`
  set Lk := 2*((κR*1*κR)*(2*(1+1/μs))^3) with hLkd
  set mc := mixedCost44 ν C with hmcd
  have hmc : 0 ≤ mc := (mixed_cost_pos hc).le
  have hLk : 0 ≤ Lk := by simp only [Lk]; positivity
  have hS1 : ∀ i0 q0 l0,|physCoef U ((1 : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)ᵀ *ᵥ energyPositionRow (U)⁻¹ i0) q0 l0| ≤
      (κR*1*κR)*Real.exp (-(μs*slabDistance i0 l0)) :=
    fun i0 q0 l0 => phys_loc U hμs.le hΨ (cloc_one μs) hΦ hκR zero_le_one hκR i0 q0 l0
  have hker : ∀ t ∈ Icc (0:ℝ) (n*B),‖(Matrix.of fun x y => newKer U⁻¹ (1*flowMat (energyDriftMatrix U)ᵀ t) x y :
      Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)‖ ≤ kerG Lk mc ‖(U)⁻¹‖ 1 t := fun t ht =>
    ker_decay_S hν hε hs hc decay zero_le_one mat_norm_one_le (by positivity) hμs hS1 ht.1 (ht.2.trans hnB)
  have hdesc := desc_test_pt hν hε hs hn dd b0 H sc a τ z hχd hχ' hχ0 G hG m P (σ:=1) (mc:=mc) (a0:=1/ν)
    (Ss:=1) (Sl:=1) (κS:=1) (δ:=0) (Lk:=Lk) hb0 hH hτH hsc hc hB hp hP hX hX' hTst decay hUB hRd hCl hμl hκl hloc
    zero_le_one mat_norm_one_le mat_norm_one_le hμs hκR zero_le_one hΨ hΦ (cloc_one μs) hLk hmc
    (fun t ht => (hker t ht).trans (kerG_mono_a hLk hmc (norm_nonneg ((U)⁻¹)) hUi t)) (by simp) hKr0 hKr
  set e : ℕ → ℕ → ℝ → ℝ := fun i l _ => descTestB ν n i l ε b0 B C p Xχ Xχ' ‖S0‖ ‖G‖ (∑ ν',|a ν'|) 1
    (κR*1*κR) μs Rd Cl κl μl Lk mc (1/ν) ‖(U)⁻¹‖ 0 Kr0 sc with hed
  have hE : ∀ r ∈ Icc 0 B,∀ i < m,∀ l ∈ range (P+1),
      ‖((n:ℝ)*ε) • descL U⁻¹ (2*i+3) (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 (i+1) l r)+
        b0 • (∫ t in (0)..Ustar n,((6:ℝ) • (cSum (j:=2*i+4) (EulerSum.returnMatrix203 U t) :
          Ten (SlabCoord (Site n M)) (2*i+4) →L[ℝ] Ten (SlabCoord (Site n M)) (2*i+4))))
          (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l r)‖ ≤ e i l r := by
    intro r hr i hi l hl
    have h := hdesc i hi l (Nat.lt_succ_iff.1 (mem_range.1 hl)) r hr
    rw [prodOp_ones,retG_one_int_eq] at h
    exact h
  have he0 : ∀ i l r,0 ≤ e i l r := fun i l r => descTestB_nonneg ν n i l (sc:=sc) hε hb00 hB hc hp hXχ hXχ'
    (norm_nonneg _) (norm_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _) zero_le_one (by positivity) hμs hRd.le hCl
    hμl hLk hmc (norm_nonneg _) le_rfl hKr0 hsc hUB
  have hη00 : 0 ≤ η0 := by
    have := hηs 0 ⟨le_rfl,hB⟩
    rwa [hχ0,abs_zero,zero_mul] at this
  have hTstc : (n:ℝ)*B+(P:ℝ)*(H+H) ≤ Tst := by
    have : (0:ℝ) ≤ ((m:ℝ)+P+2)*(n*B+2*H)+(P:ℝ)*(n*B) := by positivity
    nlinarith
  refine hco n M hε hs hn dd b0 H sc a τ z (τmax:=H) hH hH (fun ν' => by linarith [(abs_le.1 (hτH ν')).1])
    (fun ν' => (le_abs_self _).trans (hτH ν')) χ hχc G hG P m (Lχ:=Lχ) (Cχ:=Xχ) (Tst:=Tst) (B:=B) (T:=T)
    (Td:=Ustar n) (Kt:=Kt) hb0 hsc hc hT hTU hKt hδ1 hw hTstc decay hL hLip hX (fun _ => η0) continuous_const
    (fun _ => hη00) e hN hM R hδl happ hr1 hr2 hBd hτH (fun _ => F) (fun i => cperB ν n (2*i+4) ε Ac F) hFs
    (fun r hr i hi => hcper n M hn hε hs _ (Real.rpow_pos_of_pos hnr _) (hFs r hr i hi)) hE ?_ (fun i hi r _ => hηi i hi) hηs ?_ hB
  · intro r hr i hi
    refine le_trans ?_ (hηr i hi)
    have hs := sum_nonneg fun l (_ : l ∈ range (P+1)) => he0 i l r
    have := mul_le_mul_of_nonneg_right (hZF r hr i hi.le) hs
    have := mul_le_mul_of_nonneg_left this (facW_pos i).le
    simp only [e] at this ⊢
    linarith
  · intro r hr i hi
    have hTi : ((i:ℝ)+2*P+3)*(n*B+2*H) ≤ Tst := by
      have : (i:ℝ) ≤ m := by exact_mod_cast hi
      nlinarith
    have h := last_ins_slab hν hε hs hn dd b0 H sc a τ z hχd hχ' hχ0 G hG i P (pg:=p) (p:=pq i) (q:=q i) (σ:=1)
      hb0 hH hτH hsc hc1 hN1 hc hB hp (hpq i) (hq i) (fun i' hi' => hP i' (hi'.trans hi)) hX hX' hL hLip hTi decay hTst1
      decay1 hUB hU1 hRd hCl hμl hκl hloc hμs hκR hΨ hΦ hKr0 (fun i' hi' => hKr i' (hi'.trans hi)) zero_le_one
      (fun r hr i' hi' l hl => hPq i hi r hr i' hi' l hl) r hr 1 mat_norm_one_le
    have h2 := h.trans (hlast i hi)
    rw [prodOp_smul_one,facC_pow] at h2
    unfold slabPc at h2
    unfold scSum scRec
    rw [real_inner_smul_left] at h2
    rw [map_smul,real_inner_smul_left,real_inner_smul_right]
    have e2 : b0*(facW i*(facW i*inner ℝ (slabSum hν hε hs b0 H sc a τ z χ S0 P i r)
        (grP U H a τ z (2*i+4) (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i P r))))=
        (2*b0*(facW i^2*inner ℝ (slabSum hν hε hs b0 H sc a τ z χ S0 P i r)
        (grP U H a τ z (2*i+4) (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i P r))))/2 := by ring
    rw [e2,abs_div,abs_two]
    linarith

end

end SlabHeat3D
