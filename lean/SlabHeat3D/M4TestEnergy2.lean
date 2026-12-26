import SlabHeat3D.M4TestEnergy
import SlabHeat3D.M4SrcEta2

/-!
# M4: the weighted energy of the test with the fixed-window source constant

`test_energy` with `src_eta2` in place of `src_eta`: the source constant
`C_{src}=4‖G‖|b_0|w\,\mathrm{srcK}(C_1)\,13` uses the decay constant `C_1` of a fixed window
`[0,N_1]`, `N_1=A_0n`; the long-window constant `C` enters the source only through the
negligible `srcTailB`. This is the form of technical.tex, "The final time value":
`E(r)\le qE(r-T_0)+C∫χ^2+η_n` with `C` independent of `k`.
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor EulerSum Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs
local notation "D" => energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs)

include hν hε hs in
set_option maxHeartbeats 8000000 in
/-- **The weighted energy of the test on one slab**, with the source constant of the fixed window `C_1`. -/
theorem test_energy2 (hn : 0<n) (dd : J) (H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ)
    (z : ι → ℤ × ℤ) {χ χ' : ℝ → ℝ} (hχd : ∀ r,HasDerivAt χ (χ' r) r) (hχ' : Continuous χ') (hχ0 : χ 0=0)
    (G : Ten J 2) (hG : SlotSymmetric G.ofLp) (m P : ℕ)
    {b0 C1 N1 Tst1 C B R p Xχ Xχ' X Lχ Tst Rd Cl κ μ μs κR κS KW cd Lk Kr0 T0 T1 ξ ξl T cA κe Kend F η0 : ℝ}
    (hb0 : b0=n*ε^2) (hH : 0 ≤ H) (hτH : ∀ i,|τ i| ≤ H) (hsc : ∀ i,0 ≤ sc i) (hc1 : 0<C1) (hN1 : 0 ≤ N1) (hc : 0<C) (hp : 0 ≤ p)
    (hP : ∀ i ≤ m,∀ v,‖grP U H a τ z (2*i+4) v‖ ≤ p*‖v‖)
    (hX : ∀ u ∈ Icc 0 B,|χ u| ≤ Xχ) (hX' : ∀ u ∈ Icc 0 B,|χ' u| ≤ Xχ')
    (hχX : ∀ r ∈ Icc 0 B,χ r^2 ≤ X) (hχR : ∀ r,R-T0 < r → χ r=0) (hL : 0 ≤ Lχ)
    (hLip : ∀ r ∈ Icc 0 B,∀ u ∈ Icc 0 r,|χ u-χ r| ≤ Lχ*(r-u))
    (hTst : ((m:ℝ)+2*P+3)*(n*B+2*H) ≤ Tst)
    (decay : ∀ u ∈ Icc (0:ℝ) Tst,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (hTst1 : N1 ≤ Tst1) (decay1 : ∀ u ∈ Icc (0:ℝ) Tst1,positionMaximum U U⁻¹ u≤C1*(1+u)^(-((7:ℝ)/6)))
    (hUB : Ustar n ≤ n*B) (hRd : 0<Rd) (hCl : 0 ≤ Cl) (hμ : 0<μ) (hκ : 0 ≤ κ)
    (hloc : ∀ t,0 ≤ t → ∀ (q : Bool) (l i : I),|energyPositionRow (U)⁻¹ l ⬝ᵥ mflow (D) t (siteReadingRow (U)⁻¹ q i)| ≤
      Cl*Real.exp (t*κ)*Real.exp (-(μ*slabDistance l i)))
    (hμs : 0<μs) (hκR : 0 ≤ κR) (hκS : 0 ≤ κS) (hKW : 0 ≤ KW) (hLk : 0 ≤ Lk) (hKr0 : 0 ≤ Kr0)
    (hKr : ∀ i' ≤ m,riseK n ν ε C B i' ≤ Kr0)
    (hT1 : 0<T1) (hT10 : T1<T0) (hTB : T0 ≤ B) (hTR : T0 ≤ R) (hξp : 0 < ξ) (hξ1 : ξ < 1) (hξL : ξ ≤ ξl/2)
    (hT : 0 ≤ T) (hTU : T ≤ Ustar n) (hcA : 2 ≤ cA) (hκe : 0 ≤ κe) (hKend : 0 ≤ Kend)
    (Ss Sn Ss' Sn' Sl : ℝ → Matrix J J ℝ) (Rm : ∀ i : ℕ,Ten J (2*i+4) → ℝ)
    (hSnc : Continuous Sn) (hSsc : Continuous Ss)
    (hW : ∀ t ∈ Icc 0 T0,t ≠ T1 → (Sn t).PosSemidef ∧ (Ss t).PosSemidef ∧
      (Ss t-(1/2:ℝ) • (1 : Matrix J J ℝ)).PosSemidef ∧ ‖Sn t‖ ≤ 2 ∧ ‖Ss t‖ ≤ 2 ∧ ‖Sl t‖ ≤ 2 ∧ ‖Sn t-Ss t‖ ≤ κe/n)
    (hD : ∀ t ∈ Ioo 0 T0,t ≠ T1 → EDeriv Sn (Sn' t) t ∧ EDeriv Ss (Ss' t) t ∧ (Sn t)ᵀ=Sn t ∧ (Ss t)ᵀ=Ss t)
    (hA : ∀ t ∈ Ioo 0 T0,∀ s ∈ Icc T (Ustar n),
      ‖(Matrix.of fun x y => newKer (U)⁻¹ (Sl t*flowMat (D)ᵀ s) x y : Matrix J J ℝ)*(flowMat (D)ᵀ s)ᵀ‖ ≤
        kerG Lk (mixedCost44 ν (Real.exp (cd*(1+1)))) (1/ν) 2 s ∧
        kerG Lk (mixedCost44 ν (Real.exp (cd*(1+1)))) (1/ν) 2 s ≤ cA)
    (hθ : 12*b0*(∫ s in T..Ustar n,kerG Lk (mixedCost44 ν (Real.exp (cd*(1+1)))) (1/ν) 2 s) ≤ ξl/4)
    (hlev : ∀ t ∈ Ioo 0 T0,t ≠ T1 → ∀ i < m,∀ Z : Ten J (2*i+4),∀ Rise Rs Er Esw : ℝ,|Rise-Rs| ≤ Esw →
      Rs ≤ b0*inner ℝ Z ((∫ s in (0)..T,retG (Ss t) (D)ᵀ U i s) Z)+Er →
      -∑ h,wLeg (Sn t) h (Sn' t) Z+2*inner ℝ (prodOp (fun _ => Sn t) Z) ((n:ℝ) • cSum (D)ᵀ Z)+
        2*b0*inner ℝ (prodOp (fun _ => Sn t) Z) (grP U H a τ z (2*i+4) Z)+2*Rise ≤
      -ξl*((2*i+4:ℕ):ℝ)*inner ℝ (prodOp (fun _ => Sn t) Z) Z+(Rm i Z+2*(Er+Esw)))
    (htop : ∀ t ∈ Ioo 0 T0,t ≠ T1 → ∀ Z : Ten J (2*m+4),
      -∑ h,wLeg (Ss t) h (Ss' t) Z+2*inner ℝ (prodOp (fun _ => Ss t) Z) ((n:ℝ) • cSum (D)ᵀ Z)+
        2*b0*inner ℝ (prodOp (fun _ => Ss t) Z) (grP U H a τ z (2*m+4) Z) ≤
      -ξl*((2*m+4:ℕ):ℝ)*inner ℝ (prodOp (fun _ => Ss t) Z) Z+Rm m Z)
    (hloc' : ∀ t ∈ Icc 0 T0,CLoc (fromBlocks (U)⁻¹ 0 0 0) μs κR ∧ CLoc (fromBlocks (U)ᵀ 0 0 1) μs κR ∧
      CLoc (Sl t) μs κS ∧ ‖Ss t-Sl t‖ ≤ KW/(n:ℝ) ∧ ‖Sl t‖ ≤ 2 ∧
      ∀ Bt : ℝ,0 ≤ Bt → ∀ s ∈ Icc 0 (Bt*n),
        ‖(Matrix.of fun x y => newKer (U)⁻¹ (Sl t*flowMat (D)ᵀ s) x y : Matrix J J ℝ)‖ ≤
          kerG Lk (mixedCost44 ν (Real.exp (cd*(1+Bt)))) (1/ν) 2 s)
    {q1 q0 : ℝ} (hq1 : 1+ξ ≤ q1) (hq0 : 0 ≤ q0) (hq0' : q0 ≤ 1-ξ)
    (hend : ∀ {j : ℕ} (Z : Ten J j),
      q1^j*‖Z‖^2-j*3^j*(Kend*(‖Z‖*‖cSum (D)ᵀ Z‖+‖cSum (D)ᵀ Z‖^2)) ≤ inner ℝ (prodOp (fun _ => Ss 0) Z) Z ∧
      inner ℝ (prodOp (fun _ => Ss T0) Z) Z ≤ q0^j*‖Z‖^2+j*3^j*(Kend*(‖Z‖*‖cSum (D)ᵀ Z‖+‖cSum (D)ᵀ Z‖^2)))
    (hF : ∀ i ≤ m,facW i*∑ l ∈ range (P+1),recF n ν ε (coarseB (riseK n ν ε C B) (b0*p*B) (x00 n ν ε C B Xχ ‖G‖))
        (coarseB (riseK n ν ε C B) (b0*p*B) (x00 n ν ε C B Xχ' ‖G‖)) sc b0 p Xχ ‖(((n:ℝ)*ε) • riseL U⁻¹ 1) G‖ i l ≤ F)
    {R1 : ℕ → ℝ} (hRm : ∀ i ≤ m,∀ Z : Ten J (2*i+4),‖Z‖+Real.sqrt n*‖cSum (D)ᵀ Z‖ ≤ F → Rm i Z ≤ R1 i)
    (h1 : ∀ i < m,eta1B ν i n ε (R1 i) (KW/n) ‖(U)⁻¹‖ 2 cA b0 (Ustar n) (ξl/4) (κe/n) F
      (∑ l ∈ range (P+1),descTestB ν n i l ε b0 B C p Xχ Xχ' ‖(((n:ℝ)*ε) • riseL U⁻¹ 1) G‖ ‖G‖ (∑ ν',|a ν'|) 2
        (κR*κS*κR) μs Rd Cl κ μ Lk (mixedCost44 ν (Real.exp (cd*(1+B)))) (1/ν) ‖(U)⁻¹‖ (KW/n) Kr0 sc) ≤ η0)
    (h2 : R1 m ≤ η0)
    (h3 : srcEtaB n b0 ‖G‖ (wS 2 (κR*κS*κR) μs 1) (srcK ν C G) Lχ Xχ B
        (∑ m ∈ range P,(((1+3:ℕ):ℝ)*(∑ ν',|a ν'|))^(m+1)) ((κe+KW)/n) 2 F ‖(((n:ℝ)*ε) • riseL U⁻¹ 1) G‖+
      srcTailB n b0 ‖G‖ (wS 2 (κR*κS*κR) μs 1) (srcK ν C1 G) (srcK ν C G) Lχ Xχ B N1 ≤ η0)
    (hη0 : 0 ≤ η0)
    (hη4 : ∀ r1 ≤ B,∀ r,0 < r → r1-T0 < r → r < r1 → r ≠ r1-T1 → ∀ i ≤ m,
      |2*b0*inner ℝ (prodOp (fun _ => facC i • if i < m then Sn (r1-r) else Ss (r1-r))
          (slabSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL U⁻¹ 1) G) P i r))
        (slabPc U H a τ z i (recSlab U U⁻¹ ε b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL U⁻¹ 1) G) i P r))| ≤ η0) :
    let Csrc := 2*(2*‖G‖*(abs b0*(wS 2 (κR*κS*κR) μs 1*srcK ν C1 G)*13))
    let E := fun r => ∑ i ∈ range (m+1),(1+ξ)^(2*i+4)*
      ‖(facW i • slabSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL U⁻¹ 1) G) P i r)‖^2
    let η := ((2*(m+1)+1)*η0)*T0+slabEndErr m (fun i => endErrB (2*i+4) n Kend F F)
      (fun i => endErrB (2*i+4) n Kend F F) (fun _ => F) (κe/n) 2
    (∀ r ∈ Icc 0 B,E r ≤ (Csrc*X*T0+η)/(1-(1-ξ)^4)) ∧
    ∀ N : ℕ,∀ r ≤ B,R < r-N*T0 → E r ≤ ((1-ξ)^4)^N*((Csrc*X*T0+η)/(1-(1-ξ)^4))+η/(1-(1-ξ)^4) := by
  intro Csrc E η
  set S0 := (((n:ℝ)*ε) • riseL U⁻¹ 1) G with hS0d
  set Zs := fun i r => slabSum hν hε hs b0 H sc a τ z χ S0 P i r with hZsd
  have hnr : (0:ℝ)<n := by exact_mod_cast hn
  have hsn : 0<Real.sqrt n := Real.sqrt_pos.2 hnr
  have hb00 : 0 ≤ b0 := by rw [hb0]; positivity
  have hB : 0 ≤ B := hT1.le.trans (hT10.le.trans hTB)
  have hχc : Continuous χ := continuous_iff_continuousAt.2 fun r => (hχd r).continuousAt
  have hnB : (n:ℝ)*B ≤ Tst := by
    have : (0:ℝ) ≤ ((m:ℝ)+2*P+2)*(n*B+2*H) := by positivity
    nlinarith
  have decayB : ∀ u ∈ Icc (0:ℝ) (n*B),positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)) :=
    fun u hu => decay u ⟨hu.1,hu.2.trans hnB⟩
  -- the sizes of the weighted summed tensors
  have hsz := slab_sizes hν hε hs hn b0 H sc a τ z hχd hχ' hχ0 G hsc hc hB hb00 hp hX hX' m hP decayB P
  have hFz : ∀ r ∈ Icc 0 B,∀ i ≤ m,‖facW i • Zs i r‖+Real.sqrt n*‖cSum (D)ᵀ (facW i • Zs i r)‖ ≤ F := by
    intro r hr i hi
    have h := hsz i hi r hr
    rw [map_smul,norm_smul,norm_smul,Real.norm_of_nonneg (facW_pos i).le]
    have := mul_le_mul_of_nonneg_left h (facW_pos i).le
    calc facW i*‖Zs i r‖+Real.sqrt n*(facW i*‖cSum (D)ᵀ (Zs i r)‖)
        = facW i*(‖Zs i r‖+Real.sqrt n*‖cSum (D)ᵀ (Zs i r)‖) := by ring
      _ ≤ _ := this
      _ ≤ F := hF i hi
  have hFz1 : ∀ r ∈ Icc 0 B,∀ i ≤ m,‖facW i • Zs i r‖ ≤ F := fun r hr i hi => by
    have := hFz r hr i hi; have := mul_nonneg hsn.le (norm_nonneg (cSum (D)ᵀ (facW i • Zs i r))); linarith
  have hFz2 : ∀ r ∈ Icc 0 B,∀ i ≤ m,‖cSum (D)ᵀ (facW i • Zs i r)‖ ≤ F/Real.sqrt n := fun r hr i hi => by
    have := hFz r hr i hi
    rw [le_div_iff₀ hsn]; have := norm_nonneg (facW i • Zs i r); nlinarith
  have hF0 : 0 ≤ F := (norm_nonneg _).trans (hFz1 0 ⟨le_rfl,hB⟩ 0 (Nat.zero_le _))
  -- the interval position of a time
  have hpos : ∀ {r1 r : ℝ},r1 ≤ B → 0<r → r1-T0<r → r<r1 → r ∈ Icc 0 B ∧ r1-r ∈ Ioo 0 T0 ∧ r1-r ∈ Icc 0 T0 :=
    fun h1 h2 h3 h4 => ⟨⟨h2.le,(h4.le.trans h1)⟩,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  have hne : ∀ {r1 r : ℝ},r ≠ r1-T1 → r1-r ≠ T1 := fun h e => h (by linarith)
  set mcB := mixedCost44 ν (Real.exp (cd*(1+B))) with hmcBd
  have hmcB : 0 ≤ mcB := (mixed_cost_pos (Real.exp_pos _)).le
  set Edf := fun i l => descTestB ν n i l ε b0 B C p Xχ Xχ' ‖S0‖ ‖G‖ (∑ ν',|a ν'|) 2
    (κR*κS*κR) μs Rd Cl κ μ Lk mcB (1/ν) ‖(U)⁻¹‖ (KW/n) Kr0 sc with hEdfd
  have hdesc0 : ∀ r1 ≤ B,∀ r,0 < r → r1-T0 < r → r < r1 → r ≠ r1-T1 → ∀ i < m,∀ l ∈ range (P+1),
      ‖((n:ℝ)*ε) • descL U⁻¹ (2*i+3) (prodOp (fun _ => Ss (r1-r)) (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 (i+1) l r))+
        b0 • (∫ s in (0)..Ustar n,retG (Ss (r1-r)) (D)ᵀ U i s) (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i l r)‖ ≤
        Edf i l := by
    intro r1 hr1 r h0 h1 h2 h3 i hi l hl
    obtain ⟨hrB,-,hrT⟩ := hpos hr1 h0 h1 h2
    obtain ⟨hΨ,hΦ,hSL,hδ,hSl2,hker⟩ := hloc' (r1-r) hrT
    have hW' := hW (r1-r) hrT (hne h3)
    exact desc_test_pt hν hε hs hn dd b0 H sc a τ z hχd hχ' hχ0 G hG m P (σ:=2) (mc:=mcB) (a0:=1/ν) hb0 hH hτH hsc hc
      hB hp hP hX hX' hTst decay hUB hRd hCl hμ hκ hloc (by norm_num) hW'.2.2.2.2.1 hSl2 hμs hκR hκS hΨ hΦ hSL hLk hmcB
      (fun t ht => hker B hB t ⟨ht.1,by rw [mul_comm]; exact ht.2⟩) hδ hKr0 hKr i hi l (mem_range_succ_iff.1 hl) r hrB
  have hEd0 : ∀ i < m,∀ l ∈ range (P+1),0 ≤ Edf i l := by
    intro i hi l hl
    have hT0p : 0 < T0 := hT1.trans hT10
    have hr : T0/2 ≠ T0-T1 ∨ T0/4 ≠ T0-T1 := by
      by_contra h; push Not at h; linarith [h.1,h.2]
    rcases hr with hr|hr
    · exact (norm_nonneg _).trans (hdesc0 T0 hTB (T0/2) (by linarith) (by linarith) (by linarith) hr i hi l hl)
    · exact (norm_nonneg _).trans (hdesc0 T0 hTB (T0/4) (by linarith) (by linarith) (by linarith) hr i hi l hl)
  have hθ0 : 0 ≤ ξl/4 := by linarith
  have hκn : 0 ≤ κe/n := div_nonneg hκe hnr.le
  have hw0 : 0 ≤ wS 2 (κR*κS*κR) μs 1 := by unfold wS; have := le_max_left 1 (2:ℝ); positivity
  have hK0 : 0 ≤ srcK ν C1 G := by unfold srcK; have := (EulerSum.mixed_cost_pos (ν:=ν) hc1).le; positivity
  have hCs : 0 ≤ Csrc := by simp only [Csrc]; positivity
  have hEnd0 : ∀ i,0 ≤ endErrB (2*i+4) n Kend F F := fun i => by unfold endErrB; positivity
  exact slab_energy_iter hν hε hs b0 H sc a τ z hχc S0 P m Ss Sn Ss' Sn' Sl (fun _ i Z => Rm i Z) (fun _ i Z => Rm i Z)
    Edf (σ:=2) (c:=cA) (T':=Ustar n) (θ:=ξl/4) (κe:=κe/n) (Csrc:=Csrc) (η0:=η0)
    hT1 hT10 hTB hTR hξp.le hξp hξ1 hξL hb00 hT hTU (by norm_num) hcA hsc hCs hη0 hχX hχR hχ0 hSnc hSsc hW hD
    (kerG Lk (mixedCost44 ν (Real.exp (cd*(1+1)))) (1/ν) 2) (kerG_cont _ _ _ _) hA hθ0 hθ (by linarith)
    (fun t ht hne' i hi Z Rise Rs Er Esw e1 e2 => hlev t ht hne' i hi Z Rise Rs Er Esw e1 e2)
    (fun t ht hne' Z => htop t ht hne' Z) hdesc0
    (fun r1 hr1 r e0 e1 e2 e3 i hi => by
      obtain ⟨hrB,-,hrT⟩ := hpos hr1 e0 e1 e2
      have hW' := hW (r1-r) hrT (hne e3)
      obtain ⟨-,-,-,hδ,-,-⟩ := hloc' (r1-r) hrT
      have hRv := hRm i hi.le (facW i • Zs i r) (hFz r hrB i hi.le)
      have hE0 : 0 ≤ ∑ l ∈ range (P+1),Edf i l := sum_nonneg fun l hl => hEd0 i hi l hl
      have := eta1_le ν i ε (Sl (r1-r)) (Ss (r1-r)) (Sn (r1-r)) (U)⁻¹ (a:=‖(U)⁻¹‖) (σ:=2) (c:=cA) (b0:=b0)
        (T:=T) (T':=Ustar n) (θ:=ξl/4) (κn:=κe/n) (δW:=KW/n) (F:=F) (R1:=R1 i) (Ed:=∑ l ∈ range (P+1),Edf i l)
        (facW i • Zs i r) (facW (i+1) • Zs (i+1) r) (norm_nonneg _) (by norm_num) (by linarith) hb00 hT hTU hθ0 hκn
        (by rw [norm_sub_rev]; exact hδ) hW'.2.2.2.2.2.2 (hFz1 r hrB i hi.le) (hFz1 r hrB (i+1) hi) hRv hE0 le_rfl
        (fun x => riseL_le hν hε hs (2*i+3) x) (Real.sqrt_nonneg _)
      exact this.trans (h1 i hi))
    (fun r1 hr1 r e0 e1 e2 e3 => by
      obtain ⟨hrB,-,-⟩ := hpos hr1 e0 e1 e2
      exact (hRm m le_rfl _ (hFz r hrB m le_rfl)).trans h2)
    (fun r1 hr1 r e0 e1 e2 e3 => by
      obtain ⟨hrB,-,hrT⟩ := hpos hr1 e0 e1 e2
      have hW' := hW (r1-r) hrT (hne e3)
      obtain ⟨hΨ,hΦ,hSL,hδ,hSl2,-⟩ := hloc' (r1-r) hrT
      have hWn : ‖(if 0 < m then Sn (r1-r) else Ss (r1-r))‖ ≤ 2 := by
        split_ifs
        · exact hW'.2.2.2.1
        · exact hW'.2.2.2.2.1
      have hWd : ‖(if 0 < m then Sn (r1-r) else Ss (r1-r))-Sl (r1-r)‖ ≤ (κe+KW)/n := by
        rw [add_div]
        split_ifs
        · calc ‖Sn (r1-r)-Sl (r1-r)‖=‖(Sn (r1-r)-Ss (r1-r))+(Ss (r1-r)-Sl (r1-r))‖ := by abel_nf
            _ ≤ ‖Sn (r1-r)-Ss (r1-r)‖+‖Ss (r1-r)-Sl (r1-r)‖ := norm_add_le _ _
            _ ≤ κe/n+KW/n := add_le_add hW'.2.2.2.2.2.2 hδ
        · linarith
      have hTs : n*r+(P:ℝ)*(H+H) ≤ Tst := by
        have : (n:ℝ)*r ≤ n*B := mul_le_mul_of_nonneg_left hrB.2 hnr.le
        have : (0:ℝ) ≤ ((m:ℝ)+3)*(n*B+2*H)+2*P*(n*B) := by positivity
        nlinarith
      have h := src_eta2 hν hε hs hn dd b0 H sc a τ z (τmax:=H) hH hH (fun ν' => by linarith [(abs_le.1 (hτH ν')).1])
        (fun ν' => (le_abs_self _).trans (hτH ν')) χ hχc G hG P (C1:=C1) (C:=C) (N1:=N1) (r:=r) (B:=B) (Lχ:=Lχ)
        (Cχ:=Xχ) (Tst1:=Tst1) (Tst:=Tst) hb0 (hsc 0) hc1 hc hN1 hrB.1 hrB.2 hTst1 hTs decay1 decay hL (hLip r hrB) hX (W:=if 0 < m then Sn (r1-r) else Ss (r1-r))
        (Sl:=Sl (r1-r)) (σ:=2) (δW:=(κe+KW)/n) (F0:=F) (by norm_num) hWn hSl2 hμs hκR hκS hΨ hΦ hSL hWd
        (hFz1 r hrB 0 (Nat.zero_le _))
      have := h3; linarith)
    hη4 hq1 hq0 hq0' hEnd0 hEnd0
    (fun r1 hr1 i hi => by
      have h := (hend (j:=2*i+4) (facW i • Zs i r1)).1
      have h2 := end_le (j:=2*i+4) (n:=n) hKend (norm_nonneg _) (norm_nonneg _) (hFz1 r1 hr1 i hi) (hFz2 r1 hr1 i hi)
      linarith)
    (fun r hr i hi => by
      have h := (hend (j:=2*i+4) (facW i • Zs i r)).2
      have h2 := end_le (j:=2*i+4) (n:=n) hKend (norm_nonneg _) (norm_nonneg _) (hFz1 r hr i hi) (hFz2 r hr i hi)
      linarith)
    hFz1

end
end SlabHeat3D
