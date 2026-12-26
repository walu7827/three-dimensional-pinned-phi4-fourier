import SlabHeat3D.M4TestEnergy2
import SlabHeat3D.M4LastInsSlab
import SlabHeat3D.M4TestRemNegl
import SlabHeat3D.M4MonoS0

/-!
# M4: the weighted energy of the test on one slab, with explicit error inputs

`test_energy2` asks for the last insertion `hη4` as a hypothesis. Here it is supplied by
`last_ins_slab` at each level `i\le m`, with the insertion bound `‖𝒫Z_{i',l}‖\le p_i‖Z_{i',l}‖+q_i`
along the recursion from `ins_coarse` (`hins`, `p_i=j_i(B_d+T^{-2})` (the `T^{-2}` error is relative), `q_i=` `testRho`,
with `‖𝖢^{per}Z‖` from `cper_le`, `hcper`), and the sizes `‖Z_{i',l}‖+\sqrt n‖𝖢Z_{i',l}‖\le F`
from `rec_slab_F0_le`. The source size `‖S_0‖` is replaced by any bound `S_{0b}` (the bounds are
monotone in it: `M4MonoS0`), so that the error inputs do not depend on the test `G` beyond `‖G‖`.
The remainder `q_i` is monotone in the degree (`layerB_mono_j`, `cperB_mono_j`, `rhoB_mono_j`), so
one `q_i` serves all levels `i'\le i`.
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor EulerSum Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem layerB_mono_j {ν ε : ℝ} {n : ℕ} {δ : ℝ} {j j' : ℕ} {F : ℝ} (hδ : 0 ≤ δ) (hrS : 0 ≤ rootShiftC ν ε)
    (hF : 0 ≤ F) (h : j ≤ j') : layerB ν ε n δ j F ≤ layerB ν ε n δ j' F := by
  unfold layerB
  refine Real.sqrt_le_sqrt ?_
  have hj : (j:ℝ) ≤ j' := by exact_mod_cast h
  have hs : Real.sqrt j ≤ Real.sqrt j' := Real.sqrt_le_sqrt hj
  have h2 : 0 ≤ F/Real.sqrt n+j*rootShiftC ν ε*F+Real.sqrt j*F*(Real.sqrt (Real.sqrt n))⁻¹ := by positivity
  have h3 : F/Real.sqrt n+j*rootShiftC ν ε*F+Real.sqrt j*F*(Real.sqrt (Real.sqrt n))⁻¹ ≤
      F/Real.sqrt n+j'*rootShiftC ν ε*F+Real.sqrt j'*F*(Real.sqrt (Real.sqrt n))⁻¹ := by gcongr
  gcongr

theorem cperB_mono_j {ν : ℝ} (hν : 0<ν) {n j j' : ℕ} {ε A F : ℝ} (hε : 0 ≤ ε) (hA : 0 ≤ A) (hF : 0 ≤ F)
    (h : j ≤ j') : cperB ν n j ε A F ≤ cperB ν n j' ε A F := by
  unfold cperB
  have hrS : 0 ≤ rootShiftC ν ε := by unfold rootShiftC; positivity
  have hj : (j:ℝ) ≤ j' := by exact_mod_cast h
  have hl := layerB_mono_j (ν:=ν) (ε:=ε) (n:=n) (δ:=(n:ℝ)^(-(1/8:ℝ))) (F:=F) (by positivity) hrS hF h
  have hl0 : 0 ≤ layerB ν ε n ((n:ℝ)^(-(1/8:ℝ))) j F := Real.sqrt_nonneg _
  gcongr

theorem rhoB_mono_j {j j' : ℕ} {sa H rC Q κ τ₀ R mL Bd T Cp F : ℝ} (hsa : 0 ≤ sa) (hrC : 0 ≤ rC)
    (hQ : 0 ≤ Q) (hH : 0 ≤ H) (hR : 0 ≤ R) (hBd : 0 ≤ Bd) (hT : 0 ≤ T) (hF : 0 ≤ F) (hmL : 0 ≤ mL)
    (hCp : 0 ≤ Cp) (h : j ≤ j') :
    rhoB j sa H rC Q κ τ₀ R mL Bd T Cp F ≤ rhoB j' sa H rC Q κ τ₀ R mL Bd T Cp F := by
  unfold rhoB
  have hj : (j:ℝ) ≤ j' := by exact_mod_cast h
  have : 0 ≤ T^(-2:ℝ) := Real.rpow_nonneg hT _
  gcongr

theorem lastInsA_mono_E {b0 c1 E E' q : ℝ} {i P : ℕ} (hb0 : 0 ≤ b0) (hE : 0 ≤ E) (h : E ≤ E') :
    lastInsA b0 c1 E q i P ≤ lastInsA b0 c1 E' q i P := by
  unfold lastInsA
  have : 0 ≤ ((i:ℝ)+1)*((P:ℝ)+1)*4^P := by positivity
  gcongr

theorem lastInsB_mono_E {b0 σ c1 γ E E' p q B : ℝ} {i P : ℕ} (hb0 : 0 ≤ b0) (hσ : 0 ≤ σ) (hγ : 0 ≤ γ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hB : 0 ≤ B) (hE : 0 ≤ E) (h : E ≤ E') :
    lastInsB b0 σ c1 γ E p q B i P ≤ lastInsB b0 σ c1 γ E' p q B i P := by
  unfold lastInsB
  have hr : 0 < lastInsRate b0 γ p := by unfold lastInsRate; positivity
  have he : 0 ≤ Real.exp (lastInsRate b0 γ p*B)-1 := by
    have := Real.one_le_exp (mul_nonneg hr.le hB); linarith
  have hA := lastInsA_mono_E (c1:=c1) (q:=q) (i:=i) (P:=P) hb0 hE h
  have h1 : lastInsA b0 c1 E q i P/lastInsRate b0 γ p*(Real.exp (lastInsRate b0 γ p*B)-1) ≤
      lastInsA b0 c1 E' q i P/lastInsRate b0 γ p*(Real.exp (lastInsRate b0 γ p*B)-1) :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hA hr.le) he
  have h2 := Real.sqrt_le_sqrt h1
  have hw := (facW_pos i).le
  have h3 : 0 ≤ (2:ℝ)^(-(P:ℤ)) := by positivity
  have hc : 0 ≤ 4*b0*σ^(2*i+4) := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hc
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 h3) hp
  have := mul_le_mul_of_nonneg_right h2 (mul_nonneg hw hq)
  linarith

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs
local notation "D" => energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs)

include hν hε hs in
set_option maxHeartbeats 8000000 in
/-- **The weighted energy of the test on one slab**, with explicit inputs: `test_energy2` with the last
insertion from `last_ins_slab`, the insertion bound from `ins_coarse` and the source size `‖S_0‖\le S_{0b}`. -/
theorem test_energy3 (hn : 0<n) (dd : J) (H : ℝ) (sc : ℕ → ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ)
    (z : ι → ℤ × ℤ) {χ χ' : ℝ → ℝ} (hχd : ∀ r,HasDerivAt χ (χ' r) r) (hχ' : Continuous χ') (hχ0 : χ 0=0)
    (G : Ten J 2) (hG : SlotSymmetric G.ofLp) (m P : ℕ)
    {b0 C1 N1 Tst1 C B R p Xχ Xχ' X Lχ Tst Rd Cl κ μ μs κR κS KW cd Lk Kr0 T0 T1 ξ ξl T cA κe Kend F η0 S0b Tw Bd' Qi κi τi Ac : ℝ}
    (hb0 : b0=n*ε^2) (hH : 0 ≤ H) (hτH : ∀ i,|τ i| ≤ H) (hsc : ∀ i,0 ≤ sc i) (hc1 : 0<C1) (hN1 : 0 ≤ N1) (hc : 0<C) (hp : 0 ≤ p)
    (hP : ∀ i ≤ m,∀ v,‖grP U H a τ z (2*i+4) v‖ ≤ p*‖v‖)
    (hX : ∀ u ∈ Icc 0 B,|χ u| ≤ Xχ) (hX' : ∀ u ∈ Icc 0 B,|χ' u| ≤ Xχ')
    (hχX : ∀ r ∈ Icc 0 B,χ r^2 ≤ X) (hχR : ∀ r,R-T0 < r → χ r=0) (hL : 0 ≤ Lχ)
    (hLip : ∀ r ∈ Icc 0 B,∀ u ∈ Icc 0 r,|χ u-χ r| ≤ Lχ*(r-u))
    (hTst : ((m:ℝ)+2*P+3)*(n*B+2*H) ≤ Tst)
    (decay : ∀ u ∈ Icc (0:ℝ) Tst,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (hTst1 : N1 ≤ Tst1) (decay1 : ∀ u ∈ Icc (0:ℝ) Tst1,positionMaximum U U⁻¹ u≤C1*(1+u)^(-((7:ℝ)/6)))
    (hUB : Ustar n ≤ n*B) (hU1 : Ustar n ≤ Tst1) (hRd : 0<Rd) (hCl : 0 ≤ Cl) (hμ : 0<μ) (hκ : 0 ≤ κ)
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
    (hS0b : ‖(((n:ℝ)*ε) • riseL U⁻¹ 1) G‖ ≤ S0b)
    (hF : ∀ i ≤ m,facW i*∑ l ∈ range (P+1),recF n ν ε (coarseB (riseK n ν ε C B) (b0*p*B) (x00 n ν ε C B Xχ ‖G‖))
        (coarseB (riseK n ν ε C B) (b0*p*B) (x00 n ν ε C B Xχ' ‖G‖)) sc b0 p Xχ S0b i l ≤ F)
    {R1 : ℕ → ℝ} (hRm : ∀ i ≤ m,∀ Z : Ten J (2*i+4),‖Z‖+Real.sqrt n*‖cSum (D)ᵀ Z‖ ≤ F → Rm i Z ≤ R1 i)
    (h1 : ∀ i < m,eta1B ν i n ε (R1 i) (KW/n) ‖(U)⁻¹‖ 2 cA b0 (Ustar n) (ξl/4) (κe/n) F
      (∑ l ∈ range (P+1),descTestB ν n i l ε b0 B C p Xχ Xχ' S0b ‖G‖ (∑ ν',|a ν'|) 2
        (κR*κS*κR) μs Rd Cl κ μ Lk (mixedCost44 ν (Real.exp (cd*(1+B)))) (1/ν) ‖(U)⁻¹‖ (KW/n) Kr0 sc) ≤ η0)
    (h2 : R1 m ≤ η0)
    (h3 : srcEtaB n b0 ‖G‖ (wS 2 (κR*κS*κR) μs 1) (srcK ν C G) Lχ Xχ B
        (∑ m ∈ range P,(((1+3:ℕ):ℝ)*(∑ ν',|a ν'|))^(m+1)) ((κe+KW)/n) 2 F S0b+
      srcTailB n b0 ‖G‖ (wS 2 (κR*κS*κR) μs 1) (srcK ν C1 G) (srcK ν C G) Lχ Xχ B N1 ≤ η0)
    (hη0 : 0 ≤ η0)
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
          (cperB ν n (2*i+4) ε Ac F)) B i P ≤ η0) :
    let Csrc := 2*(2*‖G‖*(abs b0*(wS 2 (κR*κS*κR) μs 1*srcK ν C1 G)*13))
    let E := fun r => ∑ i ∈ range (m+1),(1+ξ)^(2*i+4)*
      ‖(facW i • slabSum hν hε hs b0 H sc a τ z χ ((((n:ℝ)*ε) • riseL U⁻¹ 1) G) P i r)‖^2
    let η := ((2*(m+1)+1)*η0)*T0+slabEndErr m (fun i => endErrB (2*i+4) n Kend F F)
      (fun i => endErrB (2*i+4) n Kend F F) (fun _ => F) (κe/n) 2
    (∀ r ∈ Icc 0 B,E r ≤ (Csrc*X*T0+η)/(1-(1-ξ)^4)) ∧
    ∀ N : ℕ,∀ r ≤ B,R < r-N*T0 → E r ≤ ((1-ξ)^4)^N*((Csrc*X*T0+η)/(1-(1-ξ)^4))+η/(1-(1-ξ)^4) := by
  intro Csrc E η
  set S0 := (((n:ℝ)*ε) • riseL U⁻¹ 1) G with hS0d
  have hnr : (0:ℝ)<n := by exact_mod_cast hn
  have hb00 : 0 ≤ b0 := by rw [hb0]; positivity
  have hB : 0 ≤ B := hT1.le.trans (hT10.le.trans hTB)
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
  -- the descent and source inputs with `‖S_0‖`
  have hσ2 : (0:ℝ) ≤ 2 := by norm_num
  have hmcB : 0 ≤ mixedCost44 ν (Real.exp (cd*(1+B))) := (mixed_cost_pos (Real.exp_pos _)).le
  have hmcC : 0 ≤ mixedCost44 ν C := (mixed_cost_pos hc).le
  have hCs0 : 0 ≤ κR*κS*κR := by positivity
  have hC10 : 0 ≤ κR*1*κR := by positivity
  have hLk1 : 0 ≤ 2*((κR*1*κR)*(2*(1+1/μs))^3) := by positivity
  have h1o : ∀ i < m,eta1B ν i n ε (R1 i) (KW/n) ‖(U)⁻¹‖ 2 cA b0 (Ustar n) (ξl/4) (κe/n) F
      (∑ l ∈ range (P+1),descTestB ν n i l ε b0 B C p Xχ Xχ' ‖S0‖ ‖G‖ (∑ ν',|a ν'|) 2
        (κR*κS*κR) μs Rd Cl κ μ Lk (mixedCost44 ν (Real.exp (cd*(1+B)))) (1/ν) ‖(U)⁻¹‖ (KW/n) Kr0 sc) ≤ η0 := by
    intro i hi
    refine le_trans ?_ (h1 i hi)
    have hs := sum_le_sum fun l (_ : l ∈ range (P+1)) => descTestB_mono_S0 ν n i l (Xχ:=Xχ) (Xχ':=Xχ')
      (Gn:=‖G‖) (Sa:=∑ ν',|a ν'|) (σ:=2) (Cs:=κR*κS*κR) (μs:=μs) (R:=Rd) (Cl:=Cl) (κ:=κ) (μ:=μ) (Lk:=Lk)
      (mc:=mixedCost44 ν (Real.exp (cd*(1+B)))) (a0:=1/ν) (ai:=‖(U)⁻¹‖) (δ:=KW/n) (Kr0:=Kr0) sc hε hb00 hB hc hp
      hXχ hXχ' (norm_nonneg _) hσ2 hLk hmcB hKr0 hCs0 hμs hS00 hS0b
    unfold eta1B
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs hF0) (facW_pos i).le
    linarith
  have h3o : srcEtaB n b0 ‖G‖ (wS 2 (κR*κS*κR) μs 1) (srcK ν C G) Lχ Xχ B
        (∑ m ∈ range P,(((1+3:ℕ):ℝ)*(∑ ν',|a ν'|))^(m+1)) ((κe+KW)/n) 2 F ‖S0‖+
      srcTailB n b0 ‖G‖ (wS 2 (κR*κS*κR) μs 1) (srcK ν C1 G) (srcK ν C G) Lχ Xχ B N1 ≤ η0 := by
    refine le_trans ?_ h3
    have := srcEtaB_mono_S0 n (b0:=b0) (G:=‖G‖) (w:=wS 2 (κR*κS*κR) μs 1) (K:=srcK ν C G) (L:=Lχ) (B:=B)
      (Sg:=∑ m ∈ range P,(((1+3:ℕ):ℝ)*(∑ ν',|a ν'|))^(m+1)) (δW:=(κe+KW)/n) (by positivity) hσ2 hF0 hXχ hS0b
    linarith
  -- the last insertion
  have hη4o : ∀ r1 ≤ B,∀ r,0 < r → r1-T0 < r → r < r1 → r ≠ r1-T1 → ∀ i ≤ m,
      |2*b0*inner ℝ (prodOp (fun _ => facC i • if i < m then Sn (r1-r) else Ss (r1-r))
          (slabSum hν hε hs b0 H sc a τ z χ S0 P i r))
        (slabPc U H a τ z i (recSlab U U⁻¹ ε b0 H sc a τ z χ S0 i P r))| ≤ η0 := by
    intro r1 hr1 r e0 e1 e2 e3 i hi
    have hrB : r ∈ Icc 0 B := ⟨e0.le,e2.le.trans hr1⟩
    have hrT : r1-r ∈ Icc 0 T0 := ⟨by linarith,by linarith⟩
    have hW' := hW (r1-r) hrT (fun h => e3 (by linarith))
    obtain ⟨hΨ,hΦ,-,-,-,-⟩ := hloc' 0 ⟨le_rfl,(hT1.trans hT10).le⟩
    have hWn : ‖(if i < m then Sn (r1-r) else Ss (r1-r))‖ ≤ 2 := by
      split_ifs
      · exact hW'.2.2.2.1
      · exact hW'.2.2.2.2.1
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
    have hL := last_ins_slab hν hε hs hn dd b0 H sc a τ z hχd hχ' hχ0 G hG i P (Tst1:=Tst1) (pg:=p)
      (p:=((2*i+4:ℕ):ℝ)*(Bd'+Tw^(-2:ℝ))) (q:=qi) (Tst:=Tst) (Rd:=Rd) (Kr0:=Kr0) (σ:=2)
      hb0 hH hτH hsc hc1 hN1 hc hB hp (mul_nonneg (Nat.cast_nonneg _) (add_nonneg hBd' hTw2)) hq0 (fun i' hi' => hP i' (hi'.trans hi)) hX hX' hL
      hLip hTi decay hTst1 decay1 hUB hU1 hRd hCl hμ hκ hloc hμs hκR hΨ hΦ hKr0 (fun i' hi' => hKr i' (hi'.trans hi))
      hσ2 hPq r hrB _ hWn
    refine hL.trans (le_trans ?_ (hη4 i hi))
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
    refine lastInsB_mono_E hb00 hσ2 hγ0 (mul_nonneg (Nat.cast_nonneg _) (add_nonneg hBd' hTw2)) hq0 hB (sum_nonneg fun i' hi' => sum_nonneg fun l hl =>
      hdn i' hi' l hl) ?_
    exact sum_le_sum fun i' _ => sum_le_sum fun l _ => descTestB_mono_S0 ν n i' l (Xχ:=Xχ) (Xχ':=Xχ')
      (Gn:=‖G‖) (Sa:=∑ ν',|a ν'|) (σ:=1) (Cs:=κR*1*κR) (μs:=μs) (R:=Rd) (Cl:=Cl) (κ:=κ) (μ:=μ)
      (Lk:=2*((κR*1*κR)*(2*(1+1/μs))^3)) (mc:=mixedCost44 ν C) (a0:=1/ν) (ai:=‖(U)⁻¹‖) (δ:=0) (Kr0:=Kr0) sc
      hε hb00 hB hc hp hXχ hXχ' (norm_nonneg _) zero_le_one hLk1 hmcC hKr0 hC10 hμs hS00 hS0b
  exact test_energy2 hν hε hs hn dd H sc a τ z hχd hχ' hχ0 G hG m P hb0 hH hτH hsc hc1 hN1 hc hp hP hX hX' hχX hχR
    hL hLip hTst decay hTst1 decay1 hUB hRd hCl hμ hκ hloc hμs hκR hκS hKW hLk hKr0 hKr hT1 hT10 hTB hTR hξp hξ1
    hξL hT hTU hcA hκe hKend Ss Sn Ss' Sn' Sl Rm hSnc hSsc hW hD hA hθ hlev htop hloc' hq1 hq0 hq0' hend hFo hRm
    h1o h2 h3o hη0 hη4o

end
end SlabHeat3D
