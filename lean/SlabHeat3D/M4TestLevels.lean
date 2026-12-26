import SlabHeat3D.M4LevelTest
import SlabHeat3D.M4RhoNegl
import SlabHeat3D.M4TopRemNegl
import SlabHeat3D.M4CmNorm
import SlabHeat3D.M4LayerCoarse
import SlabHeat3D.M4FourierSizes

/-!
# M4: the level inequality with the test insertions, along the sequence

`level_slab_seq` gives the level inequality of the slab weight with the insertions of a fixed
large time `T` (le:dir-level). The test (eq:test) inserts at the growing time `T_*`; `level_test`
switches the insertion from `T` to any `T'\ge T` at the cost of half the margin
(`switch_margin`, uniform in `T'`) and of the two comparison errors of `gr_shift_leg`. The whole
remainder is bounded by `levelRemB` (`level_rem_le`, `top_rem_le`), with explicit insertion errors
`testRho` (`rhoB` at the cut `rgCut` and the layer bound `layerB` of `layer_coarse'`) and the
insertion bound of `ins_coarse`. This is the input `hlev,htop` of `interval_energy`.
-/

namespace SlabHeat3D
open Finset Matrix EulerSum Tensor Filter Topology
open scoped Matrix.Norms.L2Operator

/-- The insertion error at the cut `rgCut` with the layer bound `layerB` (`δ=n^{-1/8}`, as in `negl_layerB`). -/
noncomputable def testRho (ν : ℝ) (j n : ℕ) (ε sa H Q κ τ₀ Bd T F Fc Cp : ℝ) : ℝ :=
  rhoB j sa H (rootShiftC ν ε) Q κ τ₀ (rgCut H κ τ₀ n) (layerB ν ε n ((n:ℝ)^(-(1/8:ℝ))) j (F+Real.sqrt n*Fc)) Bd T Cp F

theorem rhoB_mono_sa {j : ℕ} {sa sa' H rC Q κ τ₀ R mL Bd T Cp F : ℝ} (h : sa ≤ sa') (hrC : 0 ≤ rC) (hQ : 0 ≤ Q)
    (hH : 0 ≤ H) (hF : 0 ≤ F) (hmL : 0 ≤ mL) (hR : 0 ≤ R) :
    rhoB j sa H rC Q κ τ₀ R mL Bd T Cp F ≤ rhoB j sa' H rC Q κ τ₀ R mL Bd T Cp F := by
  unfold rhoB
  have hX : 0 ≤ (j:ℝ)*((rC+Q*Real.exp (2*H*κ)*Real.exp (-τ₀*R))*(2*H)*F+2*(2*R+2)*mL) := by
    have : 0 ≤ (rC+Q*Real.exp (2*H*κ)*Real.exp (-τ₀*R))*(2*H)*F := by positivity
    have : 0 ≤ 2*(2*R+2)*mL := by positivity
    positivity
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg j)) hX
  linarith

theorem rhoB_nonneg {j : ℕ} {sa H rC Q κ τ₀ R mL Bd T Cp F : ℝ} (hsa : 0 ≤ sa) (hrC : 0 ≤ rC) (hQ : 0 ≤ Q)
    (hH : 0 ≤ H) (hF : 0 ≤ F) (hmL : 0 ≤ mL) (hBd : 0 ≤ Bd) (hT : 0 ≤ T) (hCp : 0 ≤ Cp) (hR : 0 ≤ R) :
    0 ≤ rhoB j sa H rC Q κ τ₀ R mL Bd T Cp F := by
  unfold rhoB
  have h1 : 0 ≤ (rC+Q*Real.exp (2*H*κ)*Real.exp (-τ₀*R))*(2*H)*F := by positivity
  have h2 : 0 ≤ 2*(2*R+2)*mL := by positivity
  have h3 : 0 ≤ T^(-2:ℝ) := Real.rpow_nonneg hT _
  have h4 : 0 ≤ (j:ℝ)*(Bd+T^(-2:ℝ))*H*Cp := by positivity
  have h5 : 0 ≤ (j:ℝ)*sa*(j*((rC+Q*Real.exp (2*H*κ)*Real.exp (-τ₀*R))*(2*H)*F+2*(2*R+2)*mL)) := by positivity
  linarith

/-- The remainder of the level inequality with the test insertions: `levelRemB` with the insertion
error `testRho` of `level_slab_seq` and the insertion bound of `ins_coarse`, plus the two comparison
errors of `level_test`. -/
theorem le_split {A B : ℝ} (h : A ≤ B) (Y : ℝ) : A ≤ Y+(B-Y) := by linarith

theorem le_split0 {A B : ℝ} (h : A ≤ B) (Y : ℝ) : A+2*0 ≤ Y+(B-Y) := by linarith

noncomputable def testRem (ν : ℝ) (i n : ℕ) (ε τ K δ Cf D0 b0 κe KC KX sa H Bd κg τg Qg Bd1 κ1 τ1 Q1 κ2 τ2 Q2 T
    sa' H' T' F Fc Cp : ℝ) : ℝ :=
  levelRemB i n τ K (n*ε) δ Cf D0 b0 κe KC KX F Fc (testRho ν (2*i+4) n ε sa H Qg κg τg Bd T F Fc Cp)
    (((2*i+4:ℕ):ℝ)*Bd1*F+testRho ν (2*i+4) n ε sa H Q2 κ2 τ2 Bd1 T F Fc Cp+((2*i+4:ℕ):ℝ)*T^(-2:ℝ)*F)+
  2*b0*((7/4:ℝ)^(2*i+4)*F*(testRho ν (2*i+4) n ε sa H Q1 κ1 τ1 Bd1 T F Fc Cp+
    testRho ν (2*i+4) n ε sa' H' Q1 κ1 τ1 Bd1 T' F Fc Cp))

set_option maxHeartbeats 8000000 in
/-- **The level inequality with the test insertions** (le:dir-level with the insertions at any
`T'\ge T`, margin `ξ/2`): the input `hW,hD,hlev,htop` of `interval_energy`. -/
theorem test_levels {ν : ℝ} (p : 0<ν) {e0 : ℝ} (he0 : 3*e0<ν^4) (he0p : 0<e0) {ι : Type} [DecidableEq ι]
    (S : Finset ι) (TE TO : ι → C(SlabWave,ℝ))
    (hT : ∀ i,TE i ∈ trigAlg ∧ TO i ∈ trigAlg ∧ (∀ k,TE i (-k)=TE i k) ∧ ∀ k,TO i (-k)=-TO i k)
    {BT : ℝ} (hBT : ∀ i k,|TE i k| ≤ BT ∧ |TO i k| ≤ BT)
    {T1 : ℝ} (T0 : ℝ) {c d : ι → ℝ × ℝ → ℝ} (hc : ∀ i,PieceSmooth T1 (c i) ∧ PieceSmooth T1 (d i))
    {b : ℝ → ℝ → SlabWave → ℝ}
    (hbe : ∀ t x k,b t x k=∑ i ∈ S,(c i (t,x)*(Om ν k^2*TE i k)+d i (t,x)*(Om ν k*TO i k)))
    {κ bm bp : ℝ} (hκ : 0<κ) (hbm : 0 ≤ bm) (hbmp : bm ≤ bp)
    (H : ∀ τ ∈ Set.Icc (0:ℝ) 1,∀ t ∈ Set.Ioo 0 T0,t ≠ T1 → ∀ x,0 ≤ x → x ≤ 1 → ∀ k,∃ dt dx,
      HasDerivAt (fun s => 1+τ*b s x k) dt t ∧ HasDerivAt (fun y => 1+τ*b t y k) dx x ∧ ∀ b' ∈ Set.Icc bm bp,
        -dt+(-nvel ν k)*dx+2*b'*(retJ (retKernel p) (fun k => 1+τ*b t x k) k-loss208 ν k*(1+τ*b t x k)) ≤ -(κ*τ))
    (R0 : ℕ) {A : ℝ} (hA : 0 ≤ A) (b0S : ℕ → ℝ) (hb0S : ∀ k,b0S k ∈ Set.Icc bm bp)
    (nS MS : ℕ → ℕ) [∀ k,NeZero (MS k)] (εS : ℕ → ℝ) (hn : Tendsto nS atTop atTop) {Am : ℝ} (hAm : 0 ≤ Am)
    (hM : ∀ k,(nS k:ℝ) ≤ Am*MS k) (hε0 : ∀ k,0 ≤ εS k) (hs : ∀ k,3*εS k<ν^4) (hε : Tendsto εS atTop (𝓝 0))
    {ℓ1 : ℝ} (hnε : ∀ k,(nS k:ℝ)*εS k^2 ≤ ℓ1) :
    ∃ τ ξ : ℝ,0<τ ∧ τ ≤ 1 ∧ 0<ξ ∧ ∃ Cn δb KH : ℝ,0 ≤ KH ∧ 0<δb ∧ δb*driftCost ν 1^(2*(2*R0+4)) ≤ κ/432 ∧
    ∀ᶠ T in atTop,0 ≤ T ∧
    ∃ K δ Cf D0 κe KX bF KC : ℝ,0 ≤ K ∧ 0<δ ∧ 0 ≤ Cf ∧ 0 ≤ D0 ∧ 0 ≤ κe ∧ 0 ≤ KX ∧ 0<bF ∧ 0 ≤ KC ∧
    ∃ sa Hh Bd κg τg Qg Bd1 κ1 τ1 Q1 κ2 τ2 Q2 : ℝ,0 ≤ sa ∧ 0 ≤ Hh ∧ 0 ≤ Bd ∧ 0 ≤ κg ∧ 0<τg ∧ 0 ≤ Qg ∧
      0 ≤ Bd1 ∧ 0 ≤ κ1 ∧ 0<τ1 ∧ 0 ≤ Q1 ∧ 0 ≤ κ2 ∧ 0<τ2 ∧ 0 ≤ Q2 ∧
    ∀ᶠ k in atTop,∀ {fE fO : ι → ℤ → Face (MS k) → ℝ},(∀ i,PtSum A R0 (fE i) ∧ PtSum A R0 (fO i)) →
      (∀ i p x,fE i (-p) (-x)=fE i p x) → (∀ i p x,fO i (-p) (-x)=-fO i p x) →
      (∀ i ∈ S,KLoc R0 A (fE i) ∧ KLoc R0 A (fO i)) →
      (∀ i,∀ k' : SlabGrid (nS k) (MS k),perHat (wrapP (fE i)) k'=TE i (gwv k')) →
      (∀ i,∀ k' : SlabGrid (nS k) (MS k),perHat (wrapP (fO i)) k'=-Complex.I*TO i (gwv k')) →
      let U := hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k)
      let B := (energyDriftMatrix U)ᵀ
      ∃ Hb : Matrix (SlabCoord (Site (nS k) (MS k))) (SlabCoord (Site (nS k) (MS k))) ℝ,Hbᵀ=Hb ∧
      (∀ y : SlabCoord (Site (nS k) (MS k)) → ℝ,|bil Hb y y| ≤ KH*∑ l ∈ Finset.range (2*R0+5),faceMom U y l^2) ∧
      (∃ cb : ℕ → ℝ,(∀ l,|cb l| ≤ KH) ∧ Hb=∑ l ∈ Finset.range (2*R0+3),cb l • faceHM B l) ∧
      let Sw := fun t => 1+τ • (symA U ν S c d fE fO t-Cn • Hb+δb • ((B^(2*R0+4))ᵀ*B^(2*R0+4)))
      let Ss := fun t => (1/2:ℝ) • (Sw t+(Sw t)ᵀ)
      (∀ t ∈ Set.Icc 0 T0,t ≠ T1 → (Ss t)ᵀ=Ss t ∧ (Ss t).PosSemidef ∧
        (Ss t-(1/2:ℝ) • (1 : Matrix (SlabCoord (Site (nS k) (MS k))) (SlabCoord (Site (nS k) (MS k))) ℝ)).PosSemidef ∧
        ((3/2:ℝ) • (1 : Matrix (SlabCoord (Site (nS k) (MS k))) (SlabCoord (Site (nS k) (MS k))) ℝ)-Ss t).PosSemidef) ∧
      let Hr := fun r : Fin 3 → Option ({i // i ∈ S} × Bool) =>
        HmC (n:=nS k) (M:=MS k) ν (c3 ν (fun l b => rcw (gW ν S (fun i => TE i) (fun i => TO i) (r l) b)) T)
      let Kc := fun t => (12*(b0S k)) • ∑ r,posJ (n:=nS k) (M:=MS k)
          (fun x => phiW τ S c d t (r 0) x*phiW τ S c d t (r 1) x*phiW τ S c d t (r 2) x)*Hr r
      let Kc' := fun t => (12*(b0S k)) • ∑ r,posJ (n:=nS k) (M:=MS k)
          (fun x => phiWt τ T1 S c d t (r 0) x*phiW τ S c d t (r 1) x*phiW τ S c d t (r 2) x+
            phiW τ S c d t (r 0) x*phiWt τ T1 S c d t (r 1) x*phiW τ S c d t (r 2) x+
            phiW τ S c d t (r 0) x*phiW τ S c d t (r 1) x*phiWt τ T1 S c d t (r 2) x)*Hr r
      (∀ t ∈ Set.Icc 0 T0,t ≠ T1 → (Ss t+(1/(nS k:ℝ)) • symP (Kc t)).PosSemidef ∧ ‖Ss t‖ ≤ 7/4 ∧
        ‖Ss t+(1/(nS k:ℝ)) • symP (Kc t)‖ ≤ 7/4 ∧ ‖Ss t+(1/(nS k:ℝ)) • symP (Kc t)-Ss t‖ ≤ κe/(nS k:ℝ)) ∧
      ∀ t ∈ Set.Ioo 0 T0,t ≠ T1 →
      let Sn := Ss t+(1/(nS k:ℝ)) • symP (Kc t)
      let Sn' := (1/2:ℝ) • (τ • symAt U ν T1 S c d fE fO t+(τ • symAt U ν T1 S c d fE fO t)ᵀ)+
        (1/(nS k:ℝ)) • symP (Kc' t)
      EDeriv (fun t => Ss t+(1/(nS k:ℝ)) • symP (Kc t)) Sn' t ∧ Snᵀ=Sn ∧
      EDeriv Ss ((1/2:ℝ) • (τ • symAt U ν T1 S c d fE fO t+(τ • symAt U ν T1 S c d fE fO t)ᵀ)) t ∧
      ∀ T',T ≤ T' → ∀ {ι'' : Type} [Fintype ι''] (H' : ℝ) (a' τ' : ι'' → ℝ) (z' : ι'' → ℤ × ℤ),
      (∀ (s : Bool) (k : SlabWave),‖dT ν T' k s-∑ i,(a' i:ℂ)*Complex.exp (Complex.I*(τ' i*(waveSign s*om ν k)))*
        (fourier (z' i).1 k.2.1*fourier (z' i).2 k.2.2)‖ ≤ T'^(-2:ℝ)) →
      (∃ ρ : ι'' ≃ ι'',∀ i,a' (ρ i)=a' i ∧ τ' (ρ i)=τ' i ∧ z' (ρ i)=(-(z' i).1,(z' i).2)) →
      (∃ ρ : ι'' ≃ ι'',∀ i,a' (ρ i)=a' i ∧ τ' (ρ i)=τ' i ∧ z' (ρ i)=((z' i).1,-(z' i).2)) →
      0 ≤ H' → (∀ i,|τ' i| ≤ H') →
      let Rm := fun (i : ℕ) (Z : Ten (SlabCoord (Site (nS k) (MS k))) (2*i+4)) =>
        testRem ν i (nS k) (εS k) τ K δ Cf D0 (b0S k) κe KC KX sa Hh Bd κg τg Qg Bd1 κ1 τ1 Q1 κ2 τ2 Q2 T
          (∑ i,|a' i|) H' T' ‖Z‖ ‖cSum B Z‖ ‖cSum (perGen ν (nS k) (MS k)) Z‖
      (∀ i ≤ mStar (nS k),∀ (Z : Ten (SlabCoord (Site (nS k) (MS k))) (2*i+4)),
      ∀ (Rise Rs Er Esw : ℝ),|Rise-Rs| ≤ Esw →
        Rs ≤ (b0S k)*inner ℝ Z ((∫ t' in (0)..T,retG (Ss t) (energyDriftMatrix U)ᵀ U i t') Z)+Er →
      -∑ h,wLeg Sn h Sn' Z+2*inner ℝ (prodOp (fun _ => Sn) Z) ((nS k:ℝ) • cSum B Z)+
          2*(b0S k)*inner ℝ (prodOp (fun _ => Sn) Z) (grP U H' a' τ' z' (2*i+4) Z)+2*Rise ≤
        -(ξ/2)*((2*i+4:ℕ):ℝ)*inner ℝ (prodOp (fun _ => Sn) Z) Z+(Rm i Z+2*(Er+Esw))) ∧
      ∀ i ≤ mStar (nS k),∀ (Z : Ten (SlabCoord (Site (nS k) (MS k))) (2*i+4)),
      -∑ h,wLeg (Ss t) h ((1/2:ℝ) • (τ • symAt U ν T1 S c d fE fO t+(τ • symAt U ν T1 S c d fE fO t)ᵀ)) Z+
          2*inner ℝ (prodOp (fun _ => Ss t) Z) ((nS k:ℝ) • cSum B Z)+
          2*(b0S k)*inner ℝ (prodOp (fun _ => Ss t) Z) (grP U H' a' τ' z' (2*i+4) Z) ≤
        -(ξ/2)*((2*i+4:ℕ):ℝ)*inner ℝ (prodOp (fun _ => Ss t) Z) Z+Rm i Z := by
  classical
  obtain ⟨τ,ξ,hτ,hτ1,hξ,Cn,δb,KH,hKH,hδb,hδbc,hev⟩ := level_slab_seq p he0 he0p S TE TO hT hBT T0 hc hbe hκ hbm
    hbmp H R0 hA b0S hb0S nS MS εS hn hAm hM hε0 hs hε hnε
  obtain ⟨Bd1,hBd10,hBd1⟩ := dT_uniform p
  obtain ⟨κ1,τ1,Q1,hκ1,hτ1',hQ1,hgr⟩ := gr_shift_leg p
  obtain ⟨κ2,τ2,Q2,hκ2,hτ2,hQ2,hins⟩ := ins_coarse p
  obtain ⟨C0,hC0,hfs⟩ := gr_fourier_sizes p
  have hbp : 0 ≤ bp := hbm.trans hbmp
  refine ⟨τ,ξ,hτ,hτ1,hξ,Cn,δb,KH,hKH,hδb,hδbc,?_⟩
  filter_upwards [hev,switch_margin p hbp hξ,eventually_ge_atTop (2:ℝ)] with T hTe hsw hT2
  obtain ⟨hT0,K,δ,Cf,D0,κe,KX,bF,Bd,κg,τg,Qg,hK,hδ,hCf,hD0,hκe,hKX,hbF,hBd,hκg,hτg,hQg,hlev⟩ := hTe
  obtain ⟨-,δT,hδT⟩ := hsw
  obtain ⟨ι',_,a,τi,z,happ,hsa,hτb,hr1,hr2⟩ := hfs T hT2
  obtain ⟨KC,hKC0,hKC⟩ := Cm_norm p S TE TO hT T0 hc ⟨hτ.le,hτ1⟩ hT0
  have hHT : 0 ≤ T^C0 := Real.rpow_nonneg hT0 _
  have hBdT : ∀ k s,‖dT ν T k s‖ ≤ Bd1 := hBd1 T hT0
  have hlk := hlev (T^C0) a τi z happ hr1 hr2 hHT hτb
  refine ⟨hT0,K,δ,Cf,D0,κe,KX,bF,KC,hK,hδ,hCf,hD0,hκe,hKX,hbF,hKC0,T^C0,T^C0,Bd,κg,τg,Qg,Bd1,κ1,τ1,Q1,κ2,τ2,Q2,
    hHT,hHT,hBd,hκg,hτg,hQg,hBd10,hκ1,hτ1',hQ1,hκ2,hτ2,hQ2,?_⟩
  filter_upwards [hlk,hn.eventually_ge_atTop (⌈4*κe⌉₊+1)] with k hk hk1
  intro fE fO h1 h2 h3 h4 h5 h6 U B
  obtain ⟨Hb,hHb1,hHb2,hHb3,hIcc,hIcc2,hIoo⟩ := hk h1 h2 h3 h4 h5 h6
  refine ⟨Hb,hHb1,hHb2,hHb3,?_⟩
  intro Sw Ss
  refine ⟨hIcc,?_⟩
  intro Hr Kc Kc'
  refine ⟨hIcc2,fun t ht htT => ?_⟩
  intro Sn Sn'
  obtain ⟨hED,hSnT,hlv,hEDs,htp⟩ := hIoo t ht htT
  refine ⟨hED,hSnT,hEDs,fun T' hTT' ι'' _ H' a' τ' z' happ' hr1' hr2' hH' hτ' => ?_⟩
  have hn0 : 0 < nS k := by omega
  have hn0' : (0:ℝ) < nS k := by exact_mod_cast hn0
  have hκn : κe/(nS k:ℝ) ≤ 1/4 := by
    have h1 : 4*κe < nS k := by
      have := Nat.le_ceil (4*κe)
      have h2 : ((⌈4*κe⌉₊+1:ℕ):ℝ) ≤ nS k := by exact_mod_cast hk1
      push_cast at h2; linarith
    rw [div_le_iff₀ hn0']; linarith
  have hIc : t ∈ Set.Icc 0 T0 := ⟨ht.1.le,ht.2.le⟩
  obtain ⟨hSsT,hSsP,hSs12,-⟩ := hIcc t hIc htT
  obtain ⟨hSnP,hSsn,hSnn,hdn⟩ := hIcc2 t hIc htT
  obtain ⟨hdTT,hmg⟩ := hδT T' hTT'
  have hT' : 0 ≤ T' := hT0.trans hTT'
  have hδT0 : 0 ≤ δT := (norm_nonneg _).trans (hdTT (0,0,0) true)
  have hb0k := hb0S k
  have hb00 : 0 ≤ b0S k := hbm.trans hb0k.1
  have hmg' : 2*b0S k*(Real.sqrt (7/4)*(T'^(-2:ℝ)+T^(-2:ℝ)+δT)*Real.sqrt 4) ≤ ξ/2 := by
    have hX : 0 ≤ Real.sqrt (7/4)*(T'^(-2:ℝ)+T^(-2:ℝ)+δT)*Real.sqrt 4 := by
      have := Real.rpow_nonneg hT' (-2:ℝ); have := Real.rpow_nonneg hT0 (-2:ℝ); positivity
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb0k.2 (by norm_num : (0:ℝ) ≤ 2)) hX
    linarith
  have hnε0 : 0 ≤ (nS k:ℝ)*εS k := mul_nonneg (Nat.cast_nonneg _) (hε0 k)
  have hrC : 0 ≤ rootShiftC ν (εS k) := by unfold rootShiftC; have := hε0 k; positivity
  have hCm := hKC (nS k) (MS k) t hIc
  intro Rm
  constructor
  · intro i hi Z Rise Rs Er Esw hRise hRs
    have hmL := fun h l => layer_coarse' p (hε0 k) (hs k) hn0 (Real.rpow_pos_of_pos hn0' (-(1/8:ℝ))) Z le_rfl h l
    have hmL0 : 0 ≤ layerB ν (εS k) (nS k) ((nS k:ℝ)^(-(1/8:ℝ))) (2*i+4) (‖Z‖+Real.sqrt (nS k)*‖cSum B Z‖) := Real.sqrt_nonneg _
    have L1 := hlv i hi Z Rise Rs Er Esw hRise hRs (rgCut (T^C0) κg τg (nS k)) hmL
    have g1 : _ ≤ testRho ν (2*i+4) (nS k) (εS k) (T^C0) (T^C0) Q1 κ1 τ1 Bd1 T ‖Z‖ ‖cSum B Z‖
        ‖cSum (perGen ν (nS k) (MS k)) Z‖ :=
      (hgr (nS k) (MS k) (hε0 k) (hs k) hT0 a τi z happ hr1 hr2 hBdT hHT hτb (rgCut (T^C0) κ1 τ1 (nS k))
        (2*i+4) Z hmL).trans (rhoB_mono_sa hsa hrC hQ1 hHT (norm_nonneg _) hmL0 (Nat.cast_nonneg _))
    have g2 : _ ≤ testRho ν (2*i+4) (nS k) (εS k) (∑ i,|a' i|) H' Q1 κ1 τ1 Bd1 T' ‖Z‖ ‖cSum B Z‖
        ‖cSum (perGen ν (nS k) (MS k)) Z‖ :=
      hgr (nS k) (MS k) (hε0 k) (hs k) hT' a' τ' z' happ' hr1' hr2' (hBd1 T' hT') hH' hτ'
        (rgCut H' κ1 τ1 (nS k)) (2*i+4) Z hmL
    dsimp only at L1
    have LT := level_test p (hε0 k) (hs k) hT0 hT' (T^C0) H' a τi z a' τ' z' happ hr1 hr2 happ' hr1' hr2' hdTT Z
      g1 g2 hSnT hSnP hSnn hSs12 (hdn.trans hκn) hb00 (le_split L1 _) hmg'
    have hP0 := hins (nS k) (MS k) (hε0 k) (hs k) hn0 hT0 a τi z happ hr1 hr2 hBdT hHT hτb
      (rgCut (T^C0) κ2 τ2 (nS k)) (2*i+4) (Real.rpow_pos_of_pos hn0' (-(1/8:ℝ))) Z le_rfl
    have mP := rhoB_mono_sa (j:=2*i+4) (Q:=Q2) (κ:=κ2) (τ₀:=τ2) (R:=rgCut (T^C0) κ2 τ2 (nS k)) (Bd:=Bd1) (T:=T)
      (Cp:=‖cSum (perGen ν (nS k) (MS k)) Z‖) hsa hrC hQ2 hHT (norm_nonneg Z) hmL0 (Nat.cast_nonneg _)
    unfold rhoB at mP
    have hP : ‖grP (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k)) (T^C0) a τi z (2*i+4) Z‖ ≤
        ((2*i+4:ℕ):ℝ)*Bd1*‖Z‖+testRho ν (2*i+4) (nS k) (εS k) (T^C0) (T^C0) Q2 κ2 τ2 Bd1 T ‖Z‖ ‖cSum B Z‖
          ‖cSum (perGen ν (nS k) (MS k)) Z‖+((2*i+4:ℕ):ℝ)*T^(-2:ℝ)*‖Z‖ := by
      unfold testRho rhoB; linarith
    have hρ := rhoB_mono_sa (j:=2*i+4) (Q:=Qg) (κ:=κg) (τ₀:=τg) (R:=rgCut (T^C0) κg τg (nS k)) (Bd:=Bd) (T:=T)
      (Cp:=‖cSum (perGen ν (nS k) (MS k)) Z‖) hsa hrC hQg hHT (norm_nonneg Z) hmL0 (Nat.cast_nonneg _)
    have hρ0 := rhoB_nonneg (j:=2*i+4) (sa:=∑ i,|a i|) (Q:=Qg) (κ:=κg) (τ₀:=τg) (R:=rgCut (T^C0) κg τg (nS k))
      (Bd:=Bd) (T:=T) (Cp:=‖cSum (perGen ν (nS k) (MS k)) Z‖) (sum_nonneg fun _ _ => abs_nonneg _) hrC hQg hHT
      (norm_nonneg Z) hmL0 hBd hT0 (norm_nonneg _) (Nat.cast_nonneg _)
    have hR := level_rem_le i (B:=B) (ρ:=testRho ν (2*i+4) (nS k) (εS k) (T^C0) (T^C0) Qg κg τg Bd T ‖Z‖ ‖cSum B Z‖
      ‖cSum (perGen ν (nS k) (MS k)) Z‖) Z _ hτ.le hK hnε0 hδ hCf hD0 hb00 hκe hn0'.le hKX hbF.le le_rfl le_rfl hρ0
      hρ hP hCm
    unfold rhoB at hR
    show _ ≤ _+(testRem ν i (nS k) (εS k) τ K δ Cf D0 (b0S k) κe KC KX (T^C0) (T^C0) Bd κg τg Qg Bd1 κ1 τ1 Q1 κ2 τ2
      Q2 T (∑ i,|a' i|) H' T' ‖Z‖ ‖cSum B Z‖ ‖cSum (perGen ν (nS k) (MS k)) Z‖+2*(Er+Esw))
    unfold testRem
    dsimp only [Sn,Ss,Sw,Kc,Hr,B,U] at hR LT ⊢
    linarith
  · intro i hi Z
    have hmL := fun h l => layer_coarse' p (hε0 k) (hs k) hn0 (Real.rpow_pos_of_pos hn0' (-(1/8:ℝ))) Z le_rfl h l
    have hmL0 : 0 ≤ layerB ν (εS k) (nS k) ((nS k:ℝ)^(-(1/8:ℝ))) (2*i+4) (‖Z‖+Real.sqrt (nS k)*‖cSum B Z‖) := Real.sqrt_nonneg _
    have L1 := htp i hi Z (rgCut (T^C0) κg τg (nS k)) hmL
    have g1 : _ ≤ testRho ν (2*i+4) (nS k) (εS k) (T^C0) (T^C0) Q1 κ1 τ1 Bd1 T ‖Z‖ ‖cSum B Z‖
        ‖cSum (perGen ν (nS k) (MS k)) Z‖ :=
      (hgr (nS k) (MS k) (hε0 k) (hs k) hT0 a τi z happ hr1 hr2 hBdT hHT hτb (rgCut (T^C0) κ1 τ1 (nS k))
        (2*i+4) Z hmL).trans (rhoB_mono_sa hsa hrC hQ1 hHT (norm_nonneg _) hmL0 (Nat.cast_nonneg _))
    have g2 : _ ≤ testRho ν (2*i+4) (nS k) (εS k) (∑ i,|a' i|) H' Q1 κ1 τ1 Bd1 T' ‖Z‖ ‖cSum B Z‖
        ‖cSum (perGen ν (nS k) (MS k)) Z‖ :=
      hgr (nS k) (MS k) (hε0 k) (hs k) hT' a' τ' z' happ' hr1' hr2' (hBd1 T' hT') hH' hτ'
        (rgCut H' κ1 τ1 (nS k)) (2*i+4) Z hmL
    dsimp only at L1
    have hdz : ‖Ss t-Ss t‖ ≤ 1/4 := by rw [sub_self,norm_zero]; norm_num
    have LT := level_test p (hε0 k) (hs k) hT0 hT' (T^C0) H' a τi z a' τ' z' happ hr1 hr2 happ' hr1' hr2' hdTT Z
      g1 g2 hSsT hSsP hSsn hSs12 hdz hb00 (le_split0 L1 _) hmg'
    have hP0 := hins (nS k) (MS k) (hε0 k) (hs k) hn0 hT0 a τi z happ hr1 hr2 hBdT hHT hτb
      (rgCut (T^C0) κ2 τ2 (nS k)) (2*i+4) (Real.rpow_pos_of_pos hn0' (-(1/8:ℝ))) Z le_rfl
    have mP := rhoB_mono_sa (j:=2*i+4) (Q:=Q2) (κ:=κ2) (τ₀:=τ2) (R:=rgCut (T^C0) κ2 τ2 (nS k)) (Bd:=Bd1) (T:=T)
      (Cp:=‖cSum (perGen ν (nS k) (MS k)) Z‖) hsa hrC hQ2 hHT (norm_nonneg Z) hmL0 (Nat.cast_nonneg _)
    unfold rhoB at mP
    have hP : ‖grP (hartreeEnergyRoot (nS k) (MS k) p zero_le_one (hε0 k) (hs k)) (T^C0) a τi z (2*i+4) Z‖ ≤
        ((2*i+4:ℕ):ℝ)*Bd1*‖Z‖+testRho ν (2*i+4) (nS k) (εS k) (T^C0) (T^C0) Q2 κ2 τ2 Bd1 T ‖Z‖ ‖cSum B Z‖
          ‖cSum (perGen ν (nS k) (MS k)) Z‖+((2*i+4:ℕ):ℝ)*T^(-2:ℝ)*‖Z‖ := by
      unfold testRho rhoB; linarith
    have hρ := rhoB_mono_sa (j:=2*i+4) (Q:=Qg) (κ:=κg) (τ₀:=τg) (R:=rgCut (T^C0) κg τg (nS k)) (Bd:=Bd) (T:=T)
      (Cp:=‖cSum (perGen ν (nS k) (MS k)) Z‖) hsa hrC hQg hHT (norm_nonneg Z) hmL0 (Nat.cast_nonneg _)
    have hρ0 := rhoB_nonneg (j:=2*i+4) (sa:=∑ i,|a i|) (Q:=Qg) (κ:=κg) (τ₀:=τg) (R:=rgCut (T^C0) κg τg (nS k))
      (Bd:=Bd) (T:=T) (Cp:=‖cSum (perGen ν (nS k) (MS k)) Z‖) (sum_nonneg fun _ _ => abs_nonneg _) hrC hQg hHT
      (norm_nonneg Z) hmL0 hBd hT0 (norm_nonneg _) (Nat.cast_nonneg _)
    have hR := top_rem_le i (B:=B) (ρ:=testRho ν (2*i+4) (nS k) (εS k) (T^C0) (T^C0) Qg κg τg Bd T ‖Z‖ ‖cSum B Z‖
      ‖cSum (perGen ν (nS k) (MS k)) Z‖) Z _ hτ.le hK hnε0 hδ hCf hD0 hb00 hκe hn0'.le hKX hbF.le le_rfl le_rfl hρ0
      hρ hP hCm
    unfold rhoB at hR
    show _ ≤ _+testRem ν i (nS k) (εS k) τ K δ Cf D0 (b0S k) κe KC KX (T^C0) (T^C0) Bd κg τg Qg Bd1 κ1 τ1 Q1 κ2 τ2
      Q2 T (∑ i,|a' i|) H' T' ‖Z‖ ‖cSum B Z‖ ‖cSum (perGen ν (nS k) (MS k)) Z‖
    unfold testRem
    dsimp only [Sn,Ss,Sw,Kc,Hr,B,U] at hR LT ⊢
    linarith

end SlabHeat3D
