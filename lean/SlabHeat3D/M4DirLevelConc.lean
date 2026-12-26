import SlabHeat3D.M4DirLevelTop

/-!
# M4, pr:dir-energy: the bound of one level on the slab, all constants chosen

The substitution of le:dir-transport, le:dir-return (first and second line), the correction `K_c`, the
strict symbol and the face estimate into `level_full`, with the constants taken in the order of the paper:
`δ_b → τ → T,ζ → R → δ → n` large, `ε` small, along sequences `n_k→∞`, `n_kε_k^2` bounded.
-/

namespace SlabHeat3D
open Finset Matrix EulerSum Tensor Filter Topology
open scoped Matrix.Norms.L2Operator

variable {n M : ℕ} [NeZero M] in
/-- **The time derivative of the weight** `\mathcal S_n=\mathcal S_s+n^{-1}\mathrm{sym}K_c`. -/
theorem ed_weight {ι : Type} {T1 : ℝ} {c d : ι → ℝ × ℝ → ℝ} (hc : ∀ i,PieceSmooth T1 (c i) ∧ PieceSmooth T1 (d i))
    (U : Matrix (Site n M) (Site n M) ℝ) (ν : ℝ) (S : Finset ι) (fE fO : ι → ℤ → Face M → ℝ)
    (Hb X : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) (τ Cn δb N : ℝ) {t : ℝ} (ht : t ≠ T1)
    {Kc : ℝ → Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ} {Kc' : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ}
    (hK : EDeriv Kc Kc' t) :
    EDeriv (fun t => (1/2:ℝ) • ((1+τ • (symA U ν S c d fE fO t-Cn • Hb+δb • X))+(1+τ • (symA U ν S c d fE fO t-Cn • Hb+δb • X))ᵀ)+
        (1/N) • symP (Kc t))
      ((1/2:ℝ) • (τ • symAt U ν T1 S c d fE fO t+(τ • symAt U ν T1 S c d fE fO t)ᵀ)+(1/N) • symP Kc') t := by
  have h1 := ed_add (ed_const (t:=t) (1 : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ))
    (ed_smul τ (ed_add (ed_sub (symA_deriv hc U ν S fE fO ht) (ed_const (t:=t) (Cn • Hb))) (ed_const (t:=t) (δb • X))))
  have h2 := ed_smul (1/2:ℝ) (ed_add h1 (ed_transpose h1))
  have h3 := ed_smul (1/N) (ed_smul (1/2:ℝ) (ed_add hK (ed_transpose hK)))
  have h4 := ed_add h2 h3
  simp only [sub_zero,add_zero,zero_add] at h4
  exact h4

/-- The coefficient of the identity in the correction (`level_corr`) is below `c`. -/
theorem c0_le {b0 card ζc nK KtB δ1 r κ' n cc : ℝ} (hb0 : 0 ≤ b0) (hnK : nK ≤ KtB) (hδ1 : 0<δ1)
    (t1 : 12*b0*card*ζc ≤ cc/4) (t2 : 12*b0*KtB*δ1 ≤ cc/4) (h8 : 12*b0*KtB*δ1⁻¹*(4*r^2) ≤ cc/4)
    (t4 : κ'/n ≤ cc/4) : 12*b0*card*ζc+12*b0*nK*(δ1+δ1⁻¹*(4*r^2))+κ'/n ≤ cc := by
  have hq : 0 ≤ δ1+δ1⁻¹*(4*r^2) := add_nonneg hδ1.le (mul_nonneg (inv_nonneg.2 hδ1.le) (by positivity))
  have a1 : 12*b0*nK*(δ1+δ1⁻¹*(4*r^2)) ≤ 12*b0*KtB*(δ1+δ1⁻¹*(4*r^2)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnK (by linarith)) hq
  have e : 12*b0*KtB*(δ1+δ1⁻¹*(4*r^2))=12*b0*KtB*δ1+12*b0*KtB*δ1⁻¹*(4*r^2) := by ring
  linarith

theorem ed_drop0 {n M : ℕ} {F : ℝ → Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ}
    {F' : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ} {c t : ℝ}
    (h : EDeriv (fun t => F t+c • symP (0 : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)) (F'+c • symP 0) t) :
    EDeriv F F' t := by
  simpa [symP] using h

set_option maxHeartbeats 8000000 in
/-- **One level of the slab energy, all constants chosen** (pr:dir-energy). Along `n_k→∞` with
`n_kε_k^2` bounded and `ε_k→0`: there are `τ`, a margin `ξ>0` and the boundary constants, and then for
every large enough common `T` (so that the weighted kernel tail beyond `T` fits in the margin) constants such that
for every insertion `(H,a,τ,z)` approximating `D_T` to `T^{-2}`, eventually in `k`, for the weight
`\mathcal S_n=\mathcal S_s+n^{-1}\mathrm{sym}K_c` (its time derivative given) and every level `i\le m_*`,
the energy of level `i` is `\le-ξj\langle\mathcal S_nZ,Z\rangle` plus the face term `F`, the insertion
error `ρ`, the rise error `E_r+E_{sw}` and `n^{-1}`-terms. At the last level ("`\mathcal J(a)\ge0` allows
the main term of the second line to be added to the upper bound") the weight is `\mathcal S_s` itself, with
no rise and no correction: there the second line is the lower bound `W_h(\mathcal Q)\ge-ζ'W_h(1)-CW_h(E_R)`
(`mainJ_P1`), which needs `a=1+τb\ge0` (`aW_nonneg`, one more smallness of `τ`). Inputs kept: the strict
symbol (for every `τ\le1`), the bound of the trigonometric factors, and the rise (`Rs`, from `rise_weighted`).
The insertion coefficient may move with `k` inside `[b_-,b_+]` (the test takes `b_0=n_kε_k^2`): all constants
are chosen at `b_+` and compared at `b_0(k)\le b_+` (the strict symbol holds for every `b'\in[b_-,b_+]`). -/
theorem level_slab_seq {ν : ℝ} (p : 0<ν) {e0 : ℝ} (he0 : 3*e0<ν^4) (he0p : 0<e0) {ι : Type} [DecidableEq ι]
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
    ∃ K δ Cf D0 κe KX bF Bd κg τ₀ Qg : ℝ,0 ≤ K ∧ 0<δ ∧ 0 ≤ Cf ∧ 0 ≤ D0 ∧ 0 ≤ κe ∧ 0 ≤ KX ∧ 0<bF ∧
      0 ≤ Bd ∧ 0 ≤ κg ∧ 0<τ₀ ∧ 0 ≤ Qg ∧
    ∀ {ι' : Type} [Fintype ι'] (Hh : ℝ) (a τi : ι' → ℝ) (z : ι' → ℤ × ℤ),
      (∀ (s : Bool) (k : SlabWave),‖dT ν T k s-∑ i,(a i:ℂ)*Complex.exp (Complex.I*(τi i*(waveSign s*om ν k)))*
        (fourier (z i).1 k.2.1*fourier (z i).2 k.2.2)‖ ≤ T^(-2:ℝ)) →
      (∃ ρ : ι' ≃ ι',∀ i,a (ρ i)=a i ∧ τi (ρ i)=τi i ∧ z (ρ i)=(-(z i).1,(z i).2)) →
      (∃ ρ : ι' ≃ ι',∀ i,a (ρ i)=a i ∧ τi (ρ i)=τi i ∧ z (ρ i)=((z i).1,-(z i).2)) →
      0 ≤ Hh → (∀ i,|τi i| ≤ Hh) →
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
      let Cm := fun t => ∑ r,posJ (n:=nS k) (M:=MS k)
          (fun x => phiW τ S c d t (r 0) x*phiW τ S c d t (r 1) x*phiW τ S c d t (r 2) x)*
            (perGen ν (nS k) (MS k)*Hr r-Hr r*perGen ν (nS k) (MS k))
      (∀ t ∈ Set.Icc 0 T0,t ≠ T1 → (Ss t+(1/(nS k:ℝ)) • symP (Kc t)).PosSemidef ∧ ‖Ss t‖ ≤ 7/4 ∧
        ‖Ss t+(1/(nS k:ℝ)) • symP (Kc t)‖ ≤ 7/4 ∧ ‖Ss t+(1/(nS k:ℝ)) • symP (Kc t)-Ss t‖ ≤ κe/(nS k:ℝ)) ∧
      ∀ t ∈ Set.Ioo 0 T0,t ≠ T1 →
      let Sn := Ss t+(1/(nS k:ℝ)) • symP (Kc t)
      let Sn' := (1/2:ℝ) • (τ • symAt U ν T1 S c d fE fO t+(τ • symAt U ν T1 S c d fE fO t)ᵀ)+
        (1/(nS k:ℝ)) • symP (Kc' t)
      EDeriv (fun t => Ss t+(1/(nS k:ℝ)) • symP (Kc t)) Sn' t ∧ Snᵀ=Sn ∧
      (∀ i ≤ mStar (nS k),∀ (Z : Ten (SlabCoord (Site (nS k) (MS k))) (2*i+4)),
      ∀ (Rise Rs Er Esw : ℝ),|Rise-Rs| ≤ Esw →
        Rs ≤ (b0S k)*inner ℝ Z ((∫ t' in (0)..T,retG (Ss t) (energyDriftMatrix U)ᵀ U i t') Z)+Er →
      ∀ (Rg : ℕ) {mL : ℝ},(∀ h l,‖legOp (layerP (M:=MS k) l) h Z‖ ≤ mL) →
      let j := 2*i+4
      let Pz := grP U Hh a τi z j Z
      let ρ := j*(∑ i,|a i|)*(j*((rootShiftC ν (εS k)+Qg*Real.exp (2*Hh*κg)*Real.exp (-τ₀*Rg))*(2*Hh) * ‖Z‖+
          2*(2*Rg+2)*mL))+j*(Bd+T^(-2:ℝ))*Hh * ‖cSum (perGen ν (nS k) (MS k)) Z‖
      let e := κe/(nS k:ℝ);
      -∑ h,wLeg Sn h Sn' Z+2*inner ℝ (prodOp (fun _ => Sn) Z) ((nS k:ℝ) • cSum B Z)+
          2*(b0S k)*inner ℝ (prodOp (fun _ => Sn) Z) Pz+2*Rise ≤
        -ξ*j*inner ℝ (prodOp (fun _ => Sn) Z) Z+
          (τ*K*(nS k*εS k+1+1/δ)*(7/4:ℝ)^(j-1)*Cf+D0*(7/4:ℝ)^(j-1))*
            (∑ h,‖legOp (depthFace (n:=nS k) (M:=MS k) bF) h (cSum B Z)‖^2)+
          2*(b0S k)*((7/4:ℝ)^j * ‖Z‖ * ρ+j*e*(7/4:ℝ)^(j-1) * ‖Z‖ * ‖Pz‖)+2*(Er+Esw)+
          2*(b0S k)*(j*(j*(7/4:ℝ)^(j-1)*e * ‖(6:ℝ) • (Cm t)‖ * ‖Z‖^2))+j*(j*(7/4:ℝ)^(j-1)*e*KX * ‖Z‖^2)) ∧
      (EDeriv Ss ((1/2:ℝ) • (τ • symAt U ν T1 S c d fE fO t+(τ • symAt U ν T1 S c d fE fO t)ᵀ)) t ∧
      ∀ i ≤ mStar (nS k),∀ (Z : Ten (SlabCoord (Site (nS k) (MS k))) (2*i+4)),
      ∀ (Rg : ℕ) {mL : ℝ},(∀ h l,‖legOp (layerP (M:=MS k) l) h Z‖ ≤ mL) →
      let j := 2*i+4
      let Pz := grP U Hh a τi z j Z
      let ρ := j*(∑ i,|a i|)*(j*((rootShiftC ν (εS k)+Qg*Real.exp (2*Hh*κg)*Real.exp (-τ₀*Rg))*(2*Hh) * ‖Z‖+
          2*(2*Rg+2)*mL))+j*(Bd+T^(-2:ℝ))*Hh * ‖cSum (perGen ν (nS k) (MS k)) Z‖;
      -∑ h,wLeg (Ss t) h ((1/2:ℝ) • (τ • symAt U ν T1 S c d fE fO t+(τ • symAt U ν T1 S c d fE fO t)ᵀ)) Z+
          2*inner ℝ (prodOp (fun _ => Ss t) Z) ((nS k:ℝ) • cSum B Z)+
          2*(b0S k)*inner ℝ (prodOp (fun _ => Ss t) Z) Pz ≤
        -ξ*j*inner ℝ (prodOp (fun _ => Ss t) Z) Z+
          (τ*K*(nS k*εS k+1+1/δ)*(7/4:ℝ)^(j-1)*Cf+D0*(7/4:ℝ)^(j-1))*
            (∑ h,‖legOp (depthFace (n:=nS k) (M:=MS k) bF) h (cSum B Z)‖^2)+
          2*(b0S k)*((7/4:ℝ)^j * ‖Z‖ * ρ)) := by
  classical
  -- the constants fixed by the data
  obtain ⟨Kt0,Cn,bT,η₀T,CfT,hKt0,hCn,hbT,hη₀T,hCfT,hTr⟩ := dir_transport_tenC p he0 he0p.le S T0 hc A R0
  obtain ⟨Cδ,D2,hCδ,hD2,hR2⟩ := ret2_slab p he0p S TE TO (fun i _ => hT i) T0 hc R0 hA hAm
  obtain ⟨Bd,hBd0,hBd⟩ := dT_uniform p
  obtain ⟨Lφ,Gφ,hLφ,hGφ,hφ⟩ := phi3_ok S T0 hc
  obtain ⟨Gg,Lg,hGg,hLg,hWg,-,hflg⟩ := gW_ok p S TE TO (fun i _ => hT i)
  obtain ⟨sf,hsf,Lf,hLf,hfr⟩ := face_root_exp p
  obtain ⟨κg,τ₀,Qg,hκg,hτ₀,hQg,hgr⟩ := gr_shift_leg p
  obtain ⟨KR,hKR,hRDn⟩ := symRD_norm p S T0 hc (TE:=fun i => ⇑(TE i)) (TO:=fun i => ⇑(TO i)) hBT
  have hbp : 0 ≤ bp := hbm.trans hbmp
  -- `ϑ` and `δ_b`
  set ϑ := κ/(96*(bp+1)) with hϑd
  have hϑ : 0<ϑ := by positivity
  set eB := driftCost ν 1^(2*(2*R0+4)) with heB
  have heB0 : 0 ≤ eB := pow_nonneg (zero_le_one.trans (drift_cost_one zero_le_one)) _
  set δb := min (ϑ/(Cδ+1)) ((κ/(864*(bp+1)))/(eB*(1+Bd^2)/2+1)) with hδbd
  have hδb : 0<δb := lt_min (by positivity) (by positivity)
  have hδbC : |δb| * Cδ ≤ ϑ := by
    rw [abs_of_pos hδb]
    calc δb*Cδ ≤ ϑ/(Cδ+1)*(Cδ+1) := mul_le_mul (min_le_left _ _) (by linarith) hCδ (by positivity)
      _ = ϑ := by field_simp
  have hδbE : δb*eB*(1+Bd^2)/2 ≤ κ/(864*(bp+1)) := by
    have h1 : δb*(eB*(1+Bd^2)/2+1) ≤ κ/(864*(bp+1)) := by
      calc δb*(eB*(1+Bd^2)/2+1) ≤ (κ/(864*(bp+1)))/(eB*(1+Bd^2)/2+1)*(eB*(1+Bd^2)/2+1) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = κ/(864*(bp+1)) := by field_simp
    have e : δb*eB*(1+Bd^2)/2=δb*(eB*(1+Bd^2)/2+1)-δb := by ring
    rw [e]; linarith
  obtain ⟨τ1,KH,hτ1,hKH,hTr2⟩ := hTr hδb
  have hδb432' : δb*eB ≤ κ/432 := by
    have hq1 : δb*eB ≤ δb*eB*(1+Bd^2) := le_mul_of_one_le_right (mul_nonneg hδb.le heB0) (by nlinarith [sq_nonneg Bd])
    have hq2 : κ/(864*(bp+1)) ≤ κ/864 := div_le_div_of_nonneg_left hκ.le (by norm_num) (by linarith)
    have e : κ/432=2*(κ/864) := by ring
    have e2 : δb*eB*(1+Bd^2)=2*(δb*eB*(1+Bd^2)/2) := by ring
    linarith only [hq1,hq2,hδbE,e,e2]
  have hδb432 : δb*driftCost ν 1^(2*(2*R0+4)) ≤ κ/432 := hδb432'
  obtain ⟨σr,K1,Bs,Gr,Dr,KA,hσr,hK1,hDr,hKA,hRW⟩ := ret_weight_ten p he0 he0p.le S T0 hc A R0
    (fun i => ⇑(TE i)) (fun i => ⇑(TO i)) (fun i => (hT i).2.2.1) (fun i => (hT i).2.2.2) hBT hτ1.le hCn hKH
    (2*R0+5) hBd0 hBd
  set σ := min σr sf with hσd
  have hσ : 0<σ := lt_min hσr hsf
  obtain ⟨bF0,hbF0,η₀F,hη₀F,CF,hCF,hface⟩ := dir_face_third p (half_pos hσ)
  obtain ⟨Aw,hAw,haW⟩ := aW_nonneg p S TE TO (fun i _ => hT i) T0 hc
  -- `τ`
  set eE := |δb| * eB with heEd
  have heE : 0 ≤ eE := by positivity
  set τ := min (min τ1 (min 1 (1/(Aw+1)))) (min (1/(Cn*KH+1)) ((1/2)/(KA+Cn*KH+eE+1))) with hτd
  have hτ0 : 0<τ := lt_min (lt_min hτ1 (lt_min one_pos (by positivity))) (lt_min (by positivity) (by positivity))
  have hττ1 : τ ≤ τ1 := (min_le_left _ _).trans (min_le_left _ _)
  have hτ1' : τ ≤ 1 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτA : τ*Aw ≤ 1 := by
    have h1 : τ ≤ 1/(Aw+1) := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : τ*(Aw+1) ≤ 1 := by
      calc τ*(Aw+1) ≤ 1/(Aw+1)*(Aw+1) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 1 := by field_simp
    have e : τ*Aw=τ*(Aw+1)-τ := by ring
    rw [e]; linarith
  have hτCK : τ*Cn*KH ≤ 1 := by
    have h1 : τ ≤ 1/(Cn*KH+1) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : τ*(Cn*KH+1) ≤ 1 := by
      calc τ*(Cn*KH+1) ≤ 1/(Cn*KH+1)*(Cn*KH+1) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 1 := by field_simp
    have e : τ*Cn*KH=τ*(Cn*KH+1)-τ := by ring
    rw [e]; linarith
  have hτKA : τ*(KA+Cn*KH+eE) ≤ 1/2 := by
    have h1 : τ ≤ (1/2)/(KA+Cn*KH+eE+1) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : τ*(KA+Cn*KH+eE+1) ≤ 1/2 := by
      calc τ*(KA+Cn*KH+eE+1) ≤ (1/2)/(KA+Cn*KH+eE+1)*(KA+Cn*KH+eE+1) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 1/2 := by field_simp
    have e : τ*(KA+Cn*KH+eE)=τ*(KA+Cn*KH+eE+1)-τ := by ring
    rw [e]; linarith
  have hτI : τ ∈ Set.Icc (0:ℝ) 1 := ⟨hτ0.le,hτ1'⟩
  -- the strict symbol at this `τ`
  obtain ⟨RP,NP,CP,hCP,hPP⟩ := level_hP p S hT T0 hc hbe hτI hbm hbmp (H τ hτI) (ζ:=κ*τ/4) (by positivity)
  obtain ⟨RJ,NJ,CJ,hCJ,hJ⟩ := mainJ_P1 p S TE TO (fun i _ => hT i) T0 hc (ζ:=12*(τ*ϑ)) (by positivity)
  -- the common `T`
  set k1 := κ*τ/(72*(bp+1)) with hk1d
  have hk1 : 0<k1 := by positivity
  have hTt : ∀ᶠ T : ℝ in atTop,0 ≤ T ∧ D2*(1+T)^(-(1:ℝ)/6) ≤ τ*ϑ/8 ∧
      (1+2*(S.card:ℝ))*((Bs*(Dr*(1+T)^(-(1:ℝ)/6))/2)*(1+Gr^2)) ≤ k1/12 ∧ Real.sqrt 3*T^(-2:ℝ) ≤ k1/2 := by
    have h6 : Tendsto (fun T : ℝ => (1+T)^(-(1:ℝ)/6)) atTop (𝓝 0) :=
      ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/6)).comp
        (Filter.tendsto_atTop_add_const_left _ 1 Filter.tendsto_id)).congr fun T => by
          simp only [Function.comp,neg_div,id]
    have h2 : Tendsto (fun T : ℝ => T^(-2:ℝ)) atTop (𝓝 0) := tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<2)
    have a1 := (h6.const_mul D2).eventually (ge_mem_nhds (by rw [mul_zero]; have := mul_pos hτ0 hϑ; linarith : D2*0<τ*ϑ/8))
    have a2 := ((h6.const_mul Dr).const_mul Bs |>.div_const 2 |>.mul_const (1+Gr^2) |>.const_mul (1+2*(S.card:ℝ))).eventually
      (ge_mem_nhds (by simp only [mul_zero,zero_div,zero_mul]; linarith : (1+2*(S.card:ℝ))*(Bs*(Dr*0)/2*(1+Gr^2))<k1/12))
    have a3 := (h2.const_mul (Real.sqrt 3)).eventually (ge_mem_nhds (by rw [mul_zero]; linarith : Real.sqrt 3*0<k1/2))
    filter_upwards [a1,a2,a3,eventually_ge_atTop 0] with T b1 b2 b3 b4
    exact ⟨b4,b1,b2,b3⟩
  -- the margin
  set ζ' := 12*(τ*ϑ) with hζ'd
  set mPB := (κ*τ-κ*τ/4)-2*bp*ζ' with hmPBd
  have hϑe : ϑ*(96*(bp+1))=κ := by rw [hϑd]; field_simp
  have hmPB : κ*τ/2 ≤ mPB := by
    have h1 : bp*ϑ ≤ (bp+1)*ϑ := mul_le_mul_of_nonneg_right (by linarith) hϑ.le
    have h2 : 2*bp*ζ'=24*τ*(bp*ϑ) := by rw [hζ'd]; ring
    have h3 : 24*τ*((bp+1)*ϑ)=κ*τ/4 := by rw [← hϑe]; ring
    have h4 : 24*τ*(bp*ϑ) ≤ 24*τ*((bp+1)*ϑ) := mul_le_mul_of_nonneg_left h1 (by linarith)
    rw [hmPBd]; linarith
  have hmPB0 : 0 ≤ mPB := by have := mul_pos hκ hτ0; linarith
  set ξf := mPB/3 with hξfd
  have hξf : κ*τ/6 ≤ ξf := by rw [hξfd]; linarith
  have hmPBp : 0 < mPB := by have := mul_pos hκ hτ0; linarith
  have hκτ : 0<κ*τ := mul_pos hκ hτ0
  refine ⟨τ,ξf/2,hτ0,hτ1',by linarith,Cn,δb,KH,hKH,hδb,hδb432,?_⟩
  filter_upwards [hTt] with T hTT
  obtain ⟨hT0,hTD2,hTDr,hT2⟩ := hTT
  refine ⟨hT0,?_⟩
  -- the first line at `T`, `ζ`
  have hζr : 0<k1/12 := by linarith
  obtain ⟨Rr,Nr,Cr,C1,α0,hCr,hC1,hα0,hRW2⟩ := hRW hT0 hζr
  -- the second line at `T`
  obtain ⟨Rb,N2,Nr0,Cb,ε1,hCb,hε1,hR22⟩ := hR2 hCn hϑ hδbC hτ0 hτ1' hT0 hTD2
  -- the correction
  set GH := T*(Gg*(1/ν^2))^3/(2*ν) with hGHd
  have hGH : 0 ≤ GH := div_nonneg (mul_nonneg hT0 (pow_nonneg (mul_nonneg hGg (by positivity)) 3)) (by positivity)
  obtain ⟨Gk,Gt,hGk,hGt,hkc⟩ := kc_slab S T0 hc GH
  set card := (Fintype.card (Fin 3 → Option ({i // i ∈ S} × Bool)) : ℝ) with hcardd
  have hcard : 0 ≤ card := Nat.cast_nonneg _
  set κeB := |12*bp| * (card*(Gk*GH)) with hκeBd
  have hκeB : 0 ≤ κeB := mul_nonneg (abs_nonneg _) (mul_nonneg hcard (mul_nonneg hGk hGH))
  set κ'B := |12*bp| * (card*(Gt*GH)) with hκ'Bd
  have hκ'B : 0 ≤ κ'B := mul_nonneg (abs_nonneg _) (mul_nonneg hcard (mul_nonneg hGt hGH))
  set cc := κ*τ/144 with hccd
  have hcc : 0<cc := by have := mul_pos hκ hτ0; rw [hccd]; linarith
  have hcbB : 0 ≤ 12*bp*card := mul_nonneg (by linarith) hcard
  set ζc := (cc/4)/(12*bp*card+1) with hζcd
  have hζc : 0<ζc := div_pos (by linarith) (by linarith)
  obtain ⟨Rc,Nc,Cc,hCc,hcorr⟩ := level_corr p (L:=3*Gφ^2*Lφ) (G:=Gφ^3) (GH:=GH) (by positivity) (pow_nonneg hGφ 3) hGH hζc
  set KtB := card*(Gφ^3*GH) with hKtBd
  have hKtB : 0 ≤ KtB := mul_nonneg hcard (mul_nonneg (pow_nonneg hGφ 3) hGH)
  have hcKB : 0 ≤ 12*bp*KtB := mul_nonneg (by linarith) hKtB
  set δ1 := (cc/4)/(12*bp*KtB+1) with hδ1d
  have hδ1 : 0<δ1 := div_pos (by linarith) (by linarith)
  -- the Young parameters
  set a3 := κ*τ/144 with ha3d
  have ha3 : 0<a3 := by have := mul_pos hκ hτ0; rw [ha3d]; linarith
  have hτK : 0 ≤ τ*Kt0 := mul_nonneg hτ0.le hKt0
  set δ := (a3/2)/(τ*Kt0+1) with hδd
  have hδ : 0<δ := div_pos (by linarith) (by linarith)
  have hτK1 : 0 ≤ τ*K1 := mul_nonneg hτ0.le hK1
  set δr := (α0/2)/(τ*K1+1) with hδrd
  have hδr : 0<δr := div_pos (by linarith) (by linarith)
  set C1' := C1*(τ*K1*(1+1/δr)) with hC1'd
  have hC1' : 0 ≤ C1' := mul_nonneg hC1 (mul_nonneg hτK1 (by have := hδr.le; positivity))
  -- the face constants
  set CPuB := CP+2*bp*Cb with hCPuBd
  have hCPuB : 0 ≤ CPuB := add_nonneg hCP (mul_nonneg (by linarith) hCb)
  set C2B := 12*bp*card*Cc with hC2Bd
  have hC2B : 0 ≤ C2B := mul_nonneg hcbB hCc
  set C3BB := 12*bp*KtB*δ1⁻¹*(4*(Lf*faceC sf)^2+8) with hC3BBd
  have hC3BB : 0 ≤ C3BB := mul_nonneg (mul_nonneg hcKB (inv_nonneg.2 hδ1.le)) (by positivity)
  set D0a := (CPuB*Real.exp (σ*(max Rb RP))+C2B*Real.exp (σ*Rc)+C3BB)*CF+2*bp*((Cr*Real.exp (σ*Rr)+C1')*CF) with hD0ad
  set CPtB := CP+2*bp*CJ with hCPtBd
  have hCPtB : 0 ≤ CPtB := add_nonneg hCP (mul_nonneg (by linarith) hCJ)
  set D0 := D0a+CPtB*Real.exp (σ*(max RJ RP))*CF with hD0d
  have hD0a : 0 ≤ D0a := add_nonneg (mul_nonneg (add_nonneg (add_nonneg (mul_nonneg hCPuB (Real.exp_pos _).le)
    (mul_nonneg hC2B (Real.exp_pos _).le)) hC3BB) hCF) (mul_nonneg (by linarith)
      (mul_nonneg (add_nonneg (mul_nonneg hCr (Real.exp_pos _).le) hC1') hCF))
  have hD0 : 0 ≤ D0 := add_nonneg hD0a (mul_nonneg (mul_nonneg hCPtB (Real.exp_pos _).le) hCF)
  refine ⟨Kt0,δ,CfT,D0,κeB,τ*KR,min bF0 bT,Bd,κg,τ₀,Qg,hKt0,hδ,hCfT,hD0,hκeB,
    mul_nonneg hτ0.le hKR,lt_min hbF0 hbT,hBd0,hκg,hτ₀,hQg,?_⟩
  intro ι' _ Hh a τi z happ fl1 fl2 hHh hτi
  -- the conditions along the sequence
  have hnR : Tendsto (fun k => (nS k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hinv : Tendsto (fun k => 1/(nS k:ℝ)) atTop (𝓝 0) := by simpa only [one_div] using hnR.inv_tendsto_atTop
  have F1 := hn.eventually_ge_atTop (max (max (max Nr N2) (max NP Nc)) (max (2*R0+2) (max (2*Nr0+1) (⌈Am*(2*Nr0)⌉₊+1))))
  have F2 := hε.eventually (ge_mem_nhds (lt_min he0p hε1))
  have F3 := (hε.const_mul (3*(1/ν^2))).eventually
    (ge_mem_nhds (by rw [mul_zero]; exact lt_min hη₀T hη₀F : 3*(1/ν^2)*0 < min η₀T η₀F))
  have F4 := (hinv.const_mul κeB).eventually (ge_mem_nhds (by rw [mul_zero]; norm_num : κeB*0<1/4))
  have F5 := ((((hinv.add hε).add ((hε.pow 2).div_const δ)).add (hε.const_mul ℓ1)).const_mul (τ*Kt0)).eventually
    (ge_mem_nhds (by simp only [add_zero,mul_zero,zero_div,zero_pow two_ne_zero]; linarith : τ*Kt0*(0+0+0^2/δ+ℓ1*0)<a3/2))
  have F6 := (((hinv.add hε).add (hε.pow 2)).const_mul (τ*K1)).eventually
    (ge_mem_nhds (by simp only [add_zero,mul_zero,zero_pow two_ne_zero]; linarith : τ*K1*(0+0+0^2)<α0/2))
  have F7 := (hinv.const_mul κ'B).eventually (ge_mem_nhds (by rw [mul_zero]; linarith : κ'B*0<cc/4))
  have hr : Tendsto (fun k => rootShiftC ν (εS k)) atTop (𝓝 (rootShiftC ν 0)) := by
    unfold rootShiftC; exact ((hε.const_mul 3).mul_const _).div_const _
  have F8 := (((hr.pow 2).const_mul 4).const_mul (12*bp*KtB*δ1⁻¹)).eventually
    (ge_mem_nhds (by simp only [rootShiftC,mul_zero,zero_mul,zero_div,zero_pow two_ne_zero]; linarith :
      12*bp*KtB*δ1⁻¹*(4*rootShiftC ν 0^2)<cc/4))
  have hk1b : 2*bp*k1 ≤ κ*τ/36 := by
    have h1 : bp*k1 ≤ (bp+1)*k1 := mul_le_mul_of_nonneg_right (by linarith) hk1.le
    have h2 : (bp+1)*k1=κ*τ/72 := by rw [hk1d]; field_simp
    linarith
  have F9 := hsmall_eventually nS hn (m:=mPB) (ξ:=ξf) (a3:=a3) (c:=cc) (k1:=k1) (b0:=bp) (κ:=κeB) hmPB0 hbp hk1.le hκeB
    (by rw [hξfd]; linarith) (by rw [hξfd,ha3d,hccd]; linarith)
  have hℓ1 : 0 ≤ ℓ1 := (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)).trans (hnε 0)
  have hεc : ∀ᶠ k in atTop,(nS k:ℝ)*εS k ≤ Real.sqrt ℓ1*Real.sqrt (nS k) := Filter.Eventually.of_forall fun k => by
    have h0 : 0 ≤ (nS k:ℝ)*εS k := mul_nonneg (Nat.cast_nonneg _) (hε0 k)
    have h1 : ((nS k:ℝ)*εS k)^2 ≤ ℓ1*(nS k) := by
      have := mul_le_mul_of_nonneg_left (hnε k) (Nat.cast_nonneg (nS k) : (0:ℝ) ≤ nS k)
      have e : ((nS k:ℝ)*εS k)^2=(nS k:ℝ)*((nS k:ℝ)*εS k^2) := by ring
      rw [e,mul_comm ℓ1]; exact this
    rw [← Real.sqrt_mul hℓ1,← Real.sqrt_sq h0]
    exact Real.sqrt_le_sqrt h1
  have hAa : 0 ≤ τ*Kt0*(1+1/δ)*CfT := mul_nonneg (mul_nonneg hτK (by have := hδ.le; positivity)) hCfT
  have F10 := hfric_eventually nS hn εS hε0 (Real.sqrt_nonneg ℓ1) hD0 hAa hεc
  have F11 := hn.eventually_ge_atTop NJ
  filter_upwards [F1,F2,F3,F4,F5,F6,F7,F8,F9,F10,F11] with k h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  intro fE fO hPt hpE hpO hKL hTEk hTOk U B
  -- the insertion coefficient of this `k` and the constants it enters
  set b0 := b0S k with hb0d
  have hb0 : b0 ∈ Set.Icc bm bp := hb0S k
  have hb00 : 0 ≤ b0 := hbm.trans hb0.1
  have hbb : b0 ≤ bp := hb0.2
  have h12 : |12*b0| ≤ |12*bp| := by
    rw [abs_of_nonneg (by linarith),abs_of_nonneg (by linarith)]; linarith
  set κe := |12*b0| * (card*(Gk*GH)) with hκed
  have hκe : 0 ≤ κe := mul_nonneg (abs_nonneg _) (mul_nonneg hcard (mul_nonneg hGk hGH))
  have hκeB' : κe ≤ κeB := mul_le_mul_of_nonneg_right h12 (mul_nonneg hcard (mul_nonneg hGk hGH))
  set κ' := |12*b0| * (card*(Gt*GH)) with hκ'd
  have hκ' : 0 ≤ κ' := mul_nonneg (abs_nonneg _) (mul_nonneg hcard (mul_nonneg hGt hGH))
  have hκ'B' : κ' ≤ κ'B := mul_le_mul_of_nonneg_right h12 (mul_nonneg hcard (mul_nonneg hGt hGH))
  set mP := (κ*τ-κ*τ/4)-2*b0*ζ' with hmPd
  have hζ'0 : 0 ≤ ζ' := by positivity
  have hmPle : mPB ≤ mP := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbb (by norm_num : (0:ℝ) ≤ 2)) hζ'0
    rw [hmPd,hmPBd]; linarith
  have hmP0 : 0 ≤ mP := hmPB0.trans hmPle
  have hcb : 0 ≤ 12*b0*card := mul_nonneg (by linarith) hcard
  have hcK : 0 ≤ 12*b0*KtB := mul_nonneg (by linarith) hKtB
  set CPu := CP+2*b0*Cb with hCPud
  have hCPu : 0 ≤ CPu := add_nonneg hCP (mul_nonneg (by linarith) hCb)
  have hCPuB' : CPu ≤ CPuB := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbb (by norm_num : (0:ℝ) ≤ 2)) hCb
    rw [hCPud,hCPuBd]; linarith
  set C2 := 12*b0*card*Cc with hC2d
  have hC2 : 0 ≤ C2 := mul_nonneg hcb hCc
  have hC2B' : C2 ≤ C2B :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbb (by norm_num)) hcard) hCc
  set C3B := 12*b0*KtB*δ1⁻¹*(4*(Lf*faceC sf)^2+8) with hC3Bd
  have hC3B : 0 ≤ C3B := mul_nonneg (mul_nonneg hcK (inv_nonneg.2 hδ1.le)) (by positivity)
  have hC3BB' : C3B ≤ C3BB :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hbb (by norm_num)) hKtB) (inv_nonneg.2 hδ1.le)) (by positivity)
  set CPt := CP+2*b0*CJ with hCPtd
  have hCPt : 0 ≤ CPt := add_nonneg hCP (mul_nonneg (by linarith) hCJ)
  have hCPtB' : CPt ≤ CPtB := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbb (by norm_num : (0:ℝ) ≤ 2)) hCJ
    rw [hCPtd,hCPtBd]; linarith
  -- the numbers of this `k`
  have hNr : Nr ≤ nS k := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) h1
  have hN2 : N2 ≤ nS k := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) h1
  have hNP : NP ≤ nS k := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) h1
  have hNc : Nc ≤ nS k := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) h1
  have hR0n : 2*R0+2 ≤ nS k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h1
  have hNr0n : 2*Nr0+1 ≤ nS k := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) h1
  have hAmn : ⌈Am*(2*Nr0)⌉₊+1 ≤ nS k := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) h1
  have hR : 2*(R0+1)<nS k+1 := by omega
  have h2n : 2 ≤ nS k := by omega
  have hn0 : (0:ℝ)<nS k := by exact_mod_cast (show 0<nS k by omega)
  have hκn : κe/(nS k:ℝ) ≤ 1/4 :=
    (div_le_div_of_nonneg_right hκeB' hn0.le).trans (by rw [div_eq_mul_one_div]; exact h4)
  have hNr0M : 2*Nr0<MS k := by
    by_contra hc'
    replace hc' := Nat.le_of_not_lt hc'
    have a1 : (nS k:ℝ) ≤ Am*(2*Nr0) := (hM k).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hc') hAm)
    have a2 : Am*(2*Nr0) ≤ ⌈Am*(2*Nr0)⌉₊ := Nat.le_ceil _
    have a3' : ((⌈Am*(2*Nr0)⌉₊+1 : ℕ):ℝ) ≤ nS k := by exact_mod_cast hAmn
    push_cast at a3'
    linarith only [a1,a2,a3']
  have hεe0 : εS k ≤ e0 := h2.trans (min_le_left _ _)
  have hεε1 : εS k ≤ ε1 := h2.trans (min_le_right _ _)
  -- the profile
  have hprof : ∀ i,|3*εS k*(hartreeProfile (nS k) (MS k) p zero_le_one (hε0 k) (hs k) i-0)| ≤ min η₀T η₀F := by
    intro i
    obtain ⟨hv0,hv1⟩ := (physical_hartree_self_consistent (n:=nS k) (M:=MS k) p zero_le_one (hε0 k) (hs k)).1 i
    rw [sub_zero,abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hε0 k)) hv0.le)]
    calc 3*εS k*hartreeProfile (nS k) (MS k) p zero_le_one (hε0 k) (hs k) i ≤ 3*εS k*(1/ν^2) :=
          mul_le_mul_of_nonneg_left hv1 (mul_nonneg (by norm_num) (hε0 k))
      _ = 3*(1/ν^2)*εS k := by ring
      _ ≤ min η₀T η₀F := h3
  -- transport
  obtain ⟨Hb,hHbT,hHb1,hHb2,⟨cb,hcb1,hcb2⟩,hrest⟩ := hTr2 hτ0.le hττ1 hδ (nS k) (MS k) (εS k) (hε0 k) (hs k) hεe0 hR h2n 0
    (fun i => (hprof i).trans (min_le_left _ _)) (fun i => ⟨(hPt i).1,(hPt i).2,hpE i,hpO i⟩)
  refine ⟨Hb,hHbT,hHb2,⟨cb,hcb1,hcb2⟩,?_⟩
  intro Sw Ss
  refine ⟨fun t htI htT => (hrest t htI htT (Kc:=fun _ => (0 : Matrix (SlabCoord (Site (nS k) (MS k))) (SlabCoord (Site (nS k) (MS k))) ℝ))
    (Kc':=0) (κ:=0) (fun i j => by simpa using hasDerivAt_const t (0:ℝ)) (fun y => by simp [bil])
    (by rw [zero_div]; norm_num)).1,?_⟩
  intro Hr Kc Kc' Cm
  refine ⟨fun t htI htT => ?_,?_⟩
  · have hHr : ∀ r,‖Hr r‖ ≤ GH := fun r => mat_norm_of_vec _ hGH (gW_HmC_vec p S TE TO hWg hflg hT0 r)
    have hKc := hkc (nS k) (MS k) Hr hHr τ hτI t htI htT (12*b0)
    obtain ⟨⟨hSsT,hSsP,hlo,hup⟩,-⟩ := hrest t htI htT (Kc:=Kc) (Kc':=Kc' t) (κ:=κe) hKc.1 hKc.2.1 hκn
    obtain ⟨-,hSnP,-,-,hSs74,hSn74,hSnSs⟩ := sn_bounds hSsT hlo hup hκe hn0 hKc.2.1 hκn
    exact ⟨hSnP,hSs74,hSn74,hSnSs.trans (div_le_div_of_nonneg_right hκeB' hn0.le)⟩
  intro t ht htT Sn Sn'
  have htI : t ∈ Set.Icc 0 T0 := ⟨ht.1.le,ht.2.le⟩
  have hHr : ∀ r,‖Hr r‖ ≤ GH := fun r => mat_norm_of_vec _ hGH (gW_HmC_vec p S TE TO hWg hflg hT0 r)
  have hKc := hkc (nS k) (MS k) Hr hHr τ hτI t htI htT (12*b0)
  obtain ⟨⟨hSsT,hSsP,hlo,hup⟩,hZ⟩ := hrest t htI htT (Kc:=Kc) (Kc':=Kc' t) (κ:=κe) hKc.1 hKc.2.1 hκn
  obtain ⟨hSnT,hSnP,hSn4,hSn7,hSs74,hSn74,hSnSs⟩ := sn_bounds hSsT hlo hup hκe hn0 hKc.2.1 hκn
  replace hSnSs : ‖Sn-Ss t‖ ≤ κeB/(nS k:ℝ) := hSnSs.trans (div_le_div_of_nonneg_right hκeB' hn0.le)
  have hK0 : EDeriv (fun _ : ℝ => (0 : Matrix (SlabCoord (Site (nS k) (MS k))) (SlabCoord (Site (nS k) (MS k))) ℝ)) 0 t := fun i j => by
    simpa using hasDerivAt_const t (0:ℝ)
  have hed0 := ed_weight hc U ν S fE fO Hb ((B^(2*R0+4))ᵀ*B^(2*R0+4)) τ Cn δb (nS k) htT hK0
  obtain ⟨-,hZ0⟩ := hrest t htI htT (Kc:=fun _ => (0 : Matrix (SlabCoord (Site (nS k) (MS k))) (SlabCoord (Site (nS k) (MS k))) ℝ)) (Kc':=0) (κ:=0) hK0
    (fun y => by simp [bil]) (by rw [zero_div]; norm_num)
  refine ⟨ed_weight hc U ν S fE fO Hb ((B^(2*R0+4))ᵀ*B^(2*R0+4)) τ Cn δb (nS k) htT hKc.1,hSnT,?_,?_⟩
  intro i hi Z Rise Rs Er Esw hsw hrise Rg mL hmL j Pz ρ e
  have hj : j ≤ 2*mStar (nS k)+4 := by omega
  have hj4 : (4:ℝ) ≤ j := by exact_mod_cast (show 4 ≤ j by omega)
  have hI : 0 ≤ inner ℝ (prodOp (fun _ => Sn) Z) Z := prodOp_psd (fun _ => hSnP) Z
  have hIs : 0 ≤ inner ℝ (prodOp (fun _ => Ss t) Z) Z := prodOp_psd (fun _ => hSsP) Z
  -- the first line
  have hET : (δb • ((B^(2*R0+4))ᵀ*B^(2*R0+4)))ᵀ=δb • ((B^(2*R0+4))ᵀ*B^(2*R0+4)) := by
    rw [transpose_smul,transpose_mul,transpose_transpose]
  have hτK1δ : τ*K1*δr ≤ α0/2 := by
    have e1 : (τ*K1+1)*δr=α0/2 := by rw [hδrd]; field_simp
    have e2 : τ*K1*δr ≤ (τ*K1+1)*δr := by have e : (τ*K1+1)*δr=τ*K1*δr+δr := (by ring); linarith only [e,hδr]
    linarith only [e1,e2]
  have hRWc : τ*K1*(1/(nS k:ℝ)+εS k+δr+εS k^2) ≤ α0 := by
    have e : τ*K1*(1/(nS k:ℝ)+εS k+δr+εS k^2)=τ*K1*(1/(nS k:ℝ)+εS k+εS k^2)+τ*K1*δr := by ring
    rw [e]; linarith only [h6,hτK1δ]
  have hFL := hRW2 (nS k) hNr (MS k) (εS k) (hε0 k) (hs k) hεe0 hR hPt hTEk hTOk Hb _ hHbT hET hHb1 hHb2 heE
    (fun x z => hb_bil p (hε0 k) (hs k) δb (2*R0+4) x z) hτ0.le hττ1 hδr hRWc hτKA t htI Z
  dsimp only at hFL
  have hκrw : k1/12+(1+2*(S.card:ℝ))*((Bs*(Dr*(1+T)^(-(1:ℝ)/6))/2)*(1+Gr^2))+(τ*eE/2)*(1+Bd^2) ≤ k1/4 := by
    have e1 : τ*eE/2*(1+Bd^2)=τ*(δb*eB*(1+Bd^2)/2) := by rw [heEd,abs_of_pos hδb]; ring
    have e2 : τ*(κ/(864*(bp+1)))=k1/12 := by rw [hk1d]; field_simp; ring
    have e3 : τ*(δb*eB*(1+Bd^2)/2) ≤ τ*(κ/(864*(bp+1))) := mul_le_mul_of_nonneg_left hδbE hτ0.le
    linarith only [e1,e2,e3,hTDr]
  have h1F : |inner ℝ (prodOp (fun _ => Ss t) Z) (cSum (DT ν T) Z)+
      ∑ h,wLeg (Ss t) h (mainL ν τ S c d (fun i => ⇑(TE i)) (fun i => ⇑(TO i)) t) Z| ≤
      (k1/2)*j*inner ℝ (prodOp (fun _ => Ss t) Z) Z+
        (3/2:ℝ)^(j-1)*∑ h,(Cr*inner ℝ (legOp (faceBand (n:=nS k) (M:=MS k) Rr) h Z) Z+
          C1'*inner ℝ (legOp (wdiag (n:=nS k) (M:=MS k) (faceWt σ)) h Z) Z) := by
    refine hFL.trans (add_le_add ?_ ?_)
    · have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hκrw (by norm_num : (0:ℝ) ≤ 2))
        (by linarith only [hj4] : (0:ℝ) ≤ j)) hIs
      have e : 2*(k1/4)*j*inner ℝ (prodOp (fun _ => Ss t) Z) Z=(k1/2)*j*inner ℝ (prodOp (fun _ => Ss t) Z) Z := by ring
      linarith only [this,e]
    · refine mul_le_mul_of_nonneg_left (sum_le_sum fun h _ => add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (inner_legOp_mono (fun y => faceWt_bil_mono (min_le_left σr sf) y) h Z) hC1'))
        (pow_nonneg (by norm_num) _)
  -- the insertion
  have hρ0 := hgr (nS k) (MS k) (hε0 k) (hs k) hT0 a τi z happ fl1 fl2 (hBd T hT0) hHh hτi Rg j Z hmL
  have hXv := gd_vec_norm (n:=nS k) (M:=MS k) p T a τi z happ fl1 fl2
  -- the second line
  obtain ⟨Y,hY,-,hY2⟩ := hR22 (nS k) hN2 (MS k) inferInstance (hM k) (Nr:=Nr0) le_rfl (by omega) hNr0M hPt hpE hpO
    hKL (fun i _ => hTEk i) (fun i _ => hTOk i) t htI (hε0 k) (hs k) hεε1 Hb hHbT hHb1 cb hcb1 hcb2 hτCK hlo hup i Z
  have hSq := level_hS_ret Z (∫ t' in (0)..T,retG (Ss t) (energyDriftMatrix U)ᵀ U i t') Y hY
    (fun r : Fin 3 → Option ({i // i ∈ S} × Bool) => quantSymC (n:=nS k) (M:=MS k)
      (fun _ : Unit => fun x => phiW τ S c d t (r 0) x*phiW τ S c d t (r 1) x*phiW τ S c d t (r 2) x)
      (fun _ s k => jLim ν (fun l => gW ν S (fun i => TE i) (fun i => TO i) (r l)) s k)) (Cm t) Rb hb00 hsw hrise hY2
  -- the correction
  have hφL := fun r => (hφ t htI τ hτI r).1
  have hφB := fun r => (hφ t htI τ hτI r).2
  have hHv := fun r v => gW_HmC_vec (n:=nS k) (M:=MS k) p S TE TO hWg hflg hT0 r v
  obtain ⟨hKk,hPc0⟩ := hcorr (nS k) hNc (MS k) inferInstance
    (fun r x => phiW τ S c d t (r 0) x*phiW τ S c d t (r 1) x*phiW τ S c d t (r 2) x) hφL hφB Hr hHv
    (root_symm p zero_le_one (hε0 k) (hs k)) hsf hLf.le (hroot_diff_norm (n:=nS k) (M:=MS k) p (hε0 k) (hs k))
    (fun x y => hfr (nS k) (MS k) x y) hδ1 hb00 hSnP (c:=7/4) (e':=κeB/(nS k:ℝ)) (by norm_num) (by norm_num) hSn74 hSs74
    (by rw [norm_sub_rev]; exact hSnSs) hKc.2.2 Z
  have hKt : ‖∑ r,posJ (n:=nS k) (M:=MS k)
      (fun x => phiW τ S c d t (r 0) x*phiW τ S c d t (r 1) x*phiW τ S c d t (r 2) x)*Hr r‖ ≤ KtB := by
    refine ((norm_sum_le _ _).trans (sum_le_sum fun r _ => (norm_mul_le _ _).trans
      (mul_le_mul (posJ_norm_le (pow_nonneg hGφ 3) (hφB r)) (hHr r) (norm_nonneg _) (pow_nonneg hGφ 3)))).trans ?_
    rw [sum_const,card_univ,nsmul_eq_mul]
  have hWnn : ∀ y,0 ≤ bil (wdiag (n:=nS k) (M:=MS k) (faceWt sf)) y y := fun y => by
    rw [← wsum_bil]; unfold wsum
    exact add_nonneg (sum_nonneg fun l _ => mul_nonneg (faceWt_nonneg _ _) (sq_nonneg _))
      (sum_nonneg fun l _ => mul_nonneg (faceWt_nonneg _ _) (sq_nonneg _))
  have hC3le : 12*b0*‖∑ r,posJ (n:=nS k) (M:=MS k)
      (fun x => phiW τ S c d t (r 0) x*phiW τ S c d t (r 1) x*phiW τ S c d t (r 2) x)*Hr r‖*δ1⁻¹*
        (4*(Lf*faceC sf)^2+8) ≤ C3B := by
    rw [hC3Bd]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKt (by linarith only [hb00]))
      (inv_nonneg.2 hδ1.le)) (by positivity)
  have hPc := hPc0.trans (sum_le_sum fun h _ => wLeg_mono_bil hSnP (fun y => by
    simp only [bil_add,bil_smul]
    have := mul_le_mul hC3le (faceWt_bil_mono (min_le_right σr sf) y) (hWnn y) hC3B
    linarith only [this]) h Z :
      _ ≤ ∑ h,wLeg Sn h ((12*b0*card*ζc+12*b0*‖∑ r,posJ (n:=nS k) (M:=MS k)
        (fun x => phiW τ S c d t (r 0) x*phiW τ S c d t (r 1) x*phiW τ S c d t (r 2) x)*Hr r‖*
          (δ1+δ1⁻¹*(4*rootShiftC ν (εS k)^2))) • (1 : Matrix (SlabCoord (Site (nS k) (MS k))) (SlabCoord (Site (nS k) (MS k))) ℝ)+
        C2 • faceBand (n:=nS k) (M:=MS k) Rc+C3B • wdiag (n:=nS k) (M:=MS k) (faceWt σ)) Z)
  -- the readout
  have hRD : ‖τ • symRD (n:=nS k) (M:=MS k) ν T1 S c d fE fO t‖ ≤ τ*KR := by
    rw [norm_smul,Real.norm_of_nonneg hτ0.le]
    exact mul_le_mul_of_nonneg_left (hRDn (nS k) (MS k) (fun i _ => hTEk i) (fun i _ => hTOk i) t htI) hτ0.le
  -- the strict symbol
  have hP0 := hPP t ht htT b0 hb0 (nS k) hNP (MS k) inferInstance (fun i _ => hTEk i) (fun i _ => hTOk i) j (Ss t) hSsP Z
  have hPPs := level_hPP_shift hSsP Z (ζ':=ζ') (C':=Cb) (R:=Rb) hb00 hCP hCb hP0
  -- the faces
  have hD : ∀ h,‖legOp (depthFace (n:=nS k) (M:=MS k) (σ/2)) h Z‖^2 ≤
      CF*(∑ l,‖legOp (faceGamma (n:=nS k) (M:=MS k)) l Z‖^2+
        ‖legOp (depthFace (n:=nS k) (M:=MS k) (min bF0 bT)) h (cSum B Z)‖^2) := fun h =>
    (hface (nS k) (MS k) (hε0 k) (hs k) 0 h2n (fun i => (hprof i).trans (min_le_right _ _)) h Z).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (depthFace_mono (min_le_left _ _) h _)) hCF)
  have hFT : ∑ r,‖legOp (depthFace (n:=nS k) (M:=MS k) bT) r (cSum B Z)‖^2 ≤
      ∑ h,‖legOp (depthFace (n:=nS k) (M:=MS k) (min bF0 bT)) h (cSum B Z)‖^2 :=
    sum_le_sum fun h _ => depthFace_mono (min_le_right _ _) h _
  have hSF : 0 ≤ ∑ h,‖legOp (depthFace (n:=nS k) (M:=MS k) (min bF0 bT)) h (cSum B Z)‖^2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  have hSs7 : ((7/4:ℝ) • (1 : Matrix (SlabCoord (Site (nS k) (MS k))) (SlabCoord (Site (nS k) (MS k))) ℝ)-Ss t).PosSemidef := by
    have h := hup.add (Matrix.PosSemidef.one.smul (by norm_num : (0:ℝ) ≤ 1/4))
    have e : (3/2:ℝ) • (1 : Matrix (SlabCoord (Site (nS k) (MS k))) (SlabCoord (Site (nS k) (MS k))) ℝ)-Ss t+
        (1/4:ℝ) • 1=(7/4:ℝ) • 1-Ss t := by
      rw [sub_add_eq_add_sub,← add_smul]; norm_num
    rwa [e] at h
  -- the numbers
  have hsT0 : 0 ≤ τ*Kt0*(1/(nS k:ℝ)+εS k+δ+εS k^2/δ+(nS k:ℝ)*εS k^3) :=
    mul_nonneg hτK (by have := hε0 k; have := hδ.le; have := hn0.le; positivity)
  have hsT : τ*Kt0*(1/(nS k:ℝ)+εS k+δ+εS k^2/δ+(nS k:ℝ)*εS k^3) ≤ a3 := by
    have e3 : (nS k:ℝ)*εS k^3 ≤ ℓ1*εS k := by
      have := mul_le_mul_of_nonneg_right (hnε k) (hε0 k)
      have e : (nS k:ℝ)*εS k^3=(nS k:ℝ)*εS k^2*εS k := by ring
      rw [e]; exact this
    have eδ : τ*Kt0*δ ≤ a3/2 := by
      have e1 : (τ*Kt0+1)*δ=a3/2 := by rw [hδd]; field_simp
      have e2 : τ*Kt0*δ ≤ (τ*Kt0+1)*δ := by have e : (τ*Kt0+1)*δ=τ*Kt0*δ+δ := (by ring); linarith only [e,hδ]
      linarith only [e1,e2]
    have m1 := mul_le_mul_of_nonneg_left (show 1/(nS k:ℝ)+εS k+εS k^2/δ+(nS k:ℝ)*εS k^3 ≤
      1/(nS k:ℝ)+εS k+εS k^2/δ+ℓ1*εS k by linarith only [e3]) hτK
    have e : τ*Kt0*(1/(nS k:ℝ)+εS k+δ+εS k^2/δ+(nS k:ℝ)*εS k^3)=
      τ*Kt0*(1/(nS k:ℝ)+εS k+εS k^2/δ+(nS k:ℝ)*εS k^3)+τ*Kt0*δ := by ring
    rw [e]; linarith only [m1,eδ,h5]
  have hc0 : 12*b0*card*ζc+12*b0*‖∑ r,posJ (n:=nS k) (M:=MS k)
        (fun x => phiW τ S c d t (r 0) x*phiW τ S c d t (r 1) x*phiW τ S c d t (r 2) x)*Hr r‖*
          (δ1+δ1⁻¹*(4*rootShiftC ν (εS k)^2))+κ'/(nS k:ℝ) ≤ cc := by
    have t1 : 12*b0*card*ζc ≤ cc/4 := by
      have e1 : (12*bp*card+1)*ζc=cc/4 := by rw [hζcd]; field_simp
      have e0 : 12*b0*card*ζc ≤ 12*bp*card*ζc :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbb (by norm_num)) hcard) hζc.le
      have e2 : 12*bp*card*ζc ≤ (12*bp*card+1)*ζc := by have e : (12*bp*card+1)*ζc=12*bp*card*ζc+ζc := (by ring); linarith only [e,hζc]
      linarith only [e0,e1,e2]
    have hKt12 : 12*b0*‖∑ r,posJ (n:=nS k) (M:=MS k)
        (fun x => phiW τ S c d t (r 0) x*phiW τ S c d t (r 1) x*phiW τ S c d t (r 2) x)*Hr r‖ ≤ 12*b0*KtB :=
      mul_le_mul_of_nonneg_left hKt (by linarith only [hb00])
    have t2 : 12*b0*KtB*δ1 ≤ cc/4 := by
      have e1 : (12*bp*KtB+1)*δ1=cc/4 := by rw [hδ1d]; field_simp
      have e0 : 12*b0*KtB*δ1 ≤ 12*bp*KtB*δ1 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbb (by norm_num)) hKtB) hδ1.le
      have e2 : 12*bp*KtB*δ1 ≤ (12*bp*KtB+1)*δ1 := by have e : (12*bp*KtB+1)*δ1=12*bp*KtB*δ1+δ1 := (by ring); linarith only [e,hδ1]
      linarith only [e0,e1,e2]
    have t4 : κ'/(nS k:ℝ) ≤ cc/4 :=
      (div_le_div_of_nonneg_right hκ'B' hn0.le).trans (by rw [div_eq_mul_one_div]; exact h7)
    have h8' : 12*b0*KtB*δ1⁻¹*(4*rootShiftC ν (εS k)^2) ≤ cc/4 :=
      le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hbb (by norm_num)) hKtB) (inv_nonneg.2 hδ1.le)) (by positivity)) h8
    exact c0_le hb00 hKt hδ1 t1 t2 h8' t4
  have hc0n : 0 ≤ 12*b0*card*ζc+12*b0*‖∑ r,posJ (n:=nS k) (M:=MS k)
        (fun x => phiW τ S c d t (r 0) x*phiW τ S c d t (r 1) x*phiW τ S c d t (r 2) x)*Hr r‖*
          (δ1+δ1⁻¹*(4*rootShiftC ν (εS k)^2))+κ'/(nS k:ℝ) :=
    add_nonneg (add_nonneg (mul_nonneg hcb hζc.le) (mul_nonneg (mul_nonneg (by linarith only [hb00]) (norm_nonneg _))
      (add_nonneg hδ1.le (mul_nonneg (inv_nonneg.2 hδ1.le) (mul_nonneg (by norm_num) (sq_nonneg _)))))) (div_nonneg hκ' hn0.le)
  have hT2n : 0 ≤ Real.sqrt 3*T^(-2:ℝ) := mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hT0 _)
  have hk0 : k1/2+Real.sqrt 3*T^(-2:ℝ) ≤ k1 := (add_le_add le_rfl hT2).trans_eq (add_halves k1)
  have hk0n : 0 ≤ k1/2+Real.sqrt 3*T^(-2:ℝ) := add_nonneg (div_nonneg hk1.le zero_le_two) hT2n
  have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg _
  have he' : ‖Sn-Ss t‖ ≤ e := hSnSs
  have he0' : 0 ≤ e := div_nonneg hκeB hn0.le
  have hρ' : ‖Pz-cSum (DT ν T) Z-cSum (eigMat (gdsym (n:=nS k) (M:=MS k) ν T a τi z)) Z‖ ≤ ρ := hρ0
  -- `hsmall`
  have hW0 : 0 ≤ 1+j*(e*(7/4:ℝ)^(j-1))*4^j :=
    add_nonneg zero_le_one (mul_nonneg (mul_nonneg hj0 (mul_nonneg he0' (pow_nonneg (by norm_num) _))) (pow_nonneg (by norm_num) _))
  have hsm := h9 j hj _ hsT
  have m3 := mul_le_mul_of_nonneg_right hc0 (by linarith only [hj4] : (0:ℝ) ≤ 4*j)
  have m4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk0
    (by linarith only [hb00] : (0:ℝ) ≤ 2*b0)) hj0) hW0
  have m5 : 2*b0*k1*j*(1+j*(e*(7/4:ℝ)^(j-1))*4^j) ≤ 2*bp*k1*j*(1+j*(e*(7/4:ℝ)^(j-1))*4^j) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hbb (by norm_num)) hk1.le) hj0) hW0
  have hXn : 0 ≤ j*(e*(7/4:ℝ)^(j-1))*4^j :=
    mul_nonneg (mul_nonneg hj0 (mul_nonneg he0' (pow_nonneg (by norm_num) _))) (pow_nonneg (by norm_num) _)
  have hX1 : j*(e*(7/4:ℝ)^(j-1))*4^j ≤ 1 := by
    have q1 : 0 ≤ τ*Kt0*(1/(nS k:ℝ)+εS k+δ+εS k^2/δ+(nS k:ℝ)*εS k^3)*(4*j) := mul_nonneg hsT0 (by linarith only [hj4])
    have q2 : 0 ≤ cc*(4*j) := mul_nonneg hcc.le (by linarith only [hj4])
    have q3 : 0 ≤ 2*bp*k1*j*(1+j*(e*(7/4:ℝ)^(j-1))*4^j) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [hbp]) hk1.le) hj0) hW0
    have q4 : 0 ≤ ξf*j := mul_nonneg (by linarith only [hξf,hκτ]) hj0
    have hpos : 0 < mPB*(2/3)*j := by have := hmPBp; positivity
    have q5 : mPB*(2/3)*j*(j*(e*(7/4:ℝ)^(j-1))*4^j) ≤ mPB*(2/3)*j*1 := by
      have e : (mPB*(2/3)-ξf)*j=mPB*(2/3)*j*1-ξf*j := by ring
      linarith only [hsm,q1,q2,q3,q4,e]
    exact le_of_mul_le_mul_left q5 hpos
  have m6 : (mP-mPB)*(2/3)*j*(j*(e*(7/4:ℝ)^(j-1))*4^j) ≤ (mP-mPB)*(2/3)*j*1 :=
    mul_le_mul_of_nonneg_left hX1 (mul_nonneg (mul_nonneg (by linarith only [hmPle]) (by norm_num)) hj0)
  have hsmall : mP*(2/3)*j*(j*(e*(7/4:ℝ)^(j-1))*4^j)+τ*Kt0*(1/(nS k:ℝ)+εS k+δ+εS k^2/δ+(nS k:ℝ)*εS k^3)*(4*j)+
      (12*b0*card*ζc+12*b0*‖∑ r,posJ (n:=nS k) (M:=MS k)
        (fun x => phiW τ S c d t (r 0) x*phiW τ S c d t (r 1) x*phiW τ S c d t (r 2) x)*Hr r‖*
          (δ1+δ1⁻¹*(4*rootShiftC ν (εS k)^2))+κ'/(nS k:ℝ))*(4*j)+
      2*b0*(k1/2+Real.sqrt 3*T^(-2:ℝ))*j*(1+j*(e*(7/4:ℝ)^(j-1))*4^j) ≤ (mP*(2/3)-ξf)*j := by
    linarith only [hsm,m3,m4,m5,m6]
  -- `hfric`
  have hD0e : D0a*(7/4:ℝ)^(j-1)=(7/4:ℝ)^(j-1)*(CPuB*Real.exp (σ*(max Rb RP))+C2B*Real.exp (σ*Rc)+C3BB)*CF+
      2*bp*((7/4:ℝ)^(j-1)*((Cr*Real.exp (σ*Rr)+C1')*CF)) := by rw [hD0ad]; ring
  have hPB : (7/4:ℝ)^(j-1)*(CPu*Real.exp (σ*(max Rb RP))+C2*Real.exp (σ*Rc)+C3B)*CF ≤
      (7/4:ℝ)^(j-1)*(CPuB*Real.exp (σ*(max Rb RP))+C2B*Real.exp (σ*Rc)+C3BB)*CF := by
    have a : CPu*Real.exp (σ*(max Rb RP))+C2*Real.exp (σ*Rc)+C3B ≤ CPuB*Real.exp (σ*(max Rb RP))+C2B*Real.exp (σ*Rc)+C3BB :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_right hCPuB' (Real.exp_pos _).le)
        (mul_le_mul_of_nonneg_right hC2B' (Real.exp_pos _).le)) hC3BB'
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a (pow_nonneg (by norm_num) _)) hCF
  have hP1 : 0 ≤ (CPu*Real.exp (σ*(max Rb RP))+C2*Real.exp (σ*Rc)+C3B)*CF :=
    mul_nonneg (add_nonneg (add_nonneg (mul_nonneg hCPu (Real.exp_pos _).le) (mul_nonneg hC2 (Real.exp_pos _).le)) hC3B) hCF
  have hP2 : 0 ≤ (Cr*Real.exp (σ*Rr)+C1')*CF := mul_nonneg (add_nonneg (mul_nonneg hCr (Real.exp_pos _).le) hC1') hCF
  have h32 : (3/2:ℝ)^(j-1) ≤ (7/4:ℝ)^(j-1) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hDle : (7/4:ℝ)^(j-1)*(CPu*Real.exp (σ*(max Rb RP))+C2*Real.exp (σ*Rc)+C3B)*CF+
      2*b0*((3/2:ℝ)^(j-1)*((Cr*Real.exp (σ*Rr)+C1')*CF)) ≤ D0*(7/4:ℝ)^(j-1) := by
    have hm : D0a*(7/4:ℝ)^(j-1) ≤ D0*(7/4:ℝ)^(j-1) := mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (mul_nonneg (mul_nonneg hCPtB (Real.exp_pos _).le) hCF)) (pow_nonneg (by norm_num) _)
    rw [hD0e] at hm
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h32 hP2) (by linarith only [hb00] : (0:ℝ) ≤ 2*b0)
    have hb2 : 2*b0*((7/4:ℝ)^(j-1)*((Cr*Real.exp (σ*Rr)+C1')*CF)) ≤ 2*bp*((7/4:ℝ)^(j-1)*((Cr*Real.exp (σ*Rr)+C1')*CF)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbb (by norm_num)) (mul_nonneg (pow_nonneg (by norm_num) _) hP2)
    linarith only [this,hm,hPB,hb2]
  have hDn0 : 0 ≤ (7/4:ℝ)^(j-1)*(CPu*Real.exp (σ*(max Rb RP))+C2*Real.exp (σ*Rc)+C3B)*CF+
      2*b0*((3/2:ℝ)^(j-1)*((Cr*Real.exp (σ*Rr)+C1')*CF)) := by
    have a1 : 0 ≤ (7/4:ℝ)^(j-1)*(CPu*Real.exp (σ*(max Rb RP))+C2*Real.exp (σ*Rc)+C3B)*CF := by
      rw [mul_assoc]; exact mul_nonneg (pow_nonneg (by norm_num) _) hP1
    have a2 : 0 ≤ 2*b0*((3/2:ℝ)^(j-1)*((Cr*Real.exp (σ*Rr)+C1')*CF)) :=
      mul_nonneg (by linarith only [hb00]) (mul_nonneg (pow_nonneg (by norm_num) _) hP2)
    linarith only [a1,a2]
  have hA1 : τ*Kt0*((nS k:ℝ)*εS k+1+1/δ)*(7/4:ℝ)^(j-1)*CfT*j*4^(j-1) ≤
      τ*Kt0*(1+1/δ)*CfT*((nS k:ℝ)*εS k+1)*(7/4:ℝ)^(j-1)*j*4^(j-1) := by
    have hq : 0 ≤ (7/4:ℝ)^(j-1)*j*4^(j-1) := mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) hj0) (pow_nonneg (by norm_num) _)
    have hne : 0 ≤ (nS k:ℝ)*εS k := mul_nonneg hn0.le (hε0 k)
    have h1d : 0 ≤ 1/δ := by have := hδ.le; positivity
    have a1 : (nS k:ℝ)*εS k+1+1/δ ≤ (1+1/δ)*((nS k:ℝ)*εS k+1) := by
      have h := mul_nonneg h1d hne
      have e : (1+1/δ)*((nS k:ℝ)*εS k+1)=(nS k:ℝ)*εS k+1+1/δ+1/δ*((nS k:ℝ)*εS k) := by ring
      linarith only [h,e]
    have a2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a1 hτK) (mul_nonneg hCfT hq)
    have e1 : τ*Kt0*((nS k:ℝ)*εS k+1+1/δ)*(7/4:ℝ)^(j-1)*CfT*j*4^(j-1)=
      τ*Kt0*((nS k:ℝ)*εS k+1+1/δ)*(CfT*((7/4:ℝ)^(j-1)*j*4^(j-1))) := by ring
    have e2 : τ*Kt0*(1+1/δ)*CfT*((nS k:ℝ)*εS k+1)*(7/4:ℝ)^(j-1)*j*4^(j-1)=
      τ*Kt0*((1+1/δ)*((nS k:ℝ)*εS k+1))*(CfT*((7/4:ℝ)^(j-1)*j*4^(j-1))) := by ring
    rw [e1,e2]; exact a2
  obtain ⟨hfric,hDn⟩ := h10 j hj _ _ hDn0 hDle hA1
  -- `level_full`
  have hne : 0 ≤ (nS k:ℝ)*εS k := mul_nonneg hn0.le (hε0 k)
  have hA2 : 0 ≤ τ*Kt0*((nS k:ℝ)*εS k+1+1/δ)*(7/4:ℝ)^(j-1)*CfT :=
    mul_nonneg (mul_nonneg (mul_nonneg hτK (by have := hδ.le; positivity)) (pow_nonneg (by norm_num) _)) hCfT
  have hL := level_full (j:=j) (Ss:=Ss t) (Sn:=Sn) (Sn':=Sn') (B:=B) Z Pz hSnT hSsP hlo hup hSs7 hSnP hSn4 hSn7
    hSs74 hSn74 he' (fun h => ‖legOp (depthFace (n:=nS k) (M:=MS k) (min bF0 bT)) h (cSum B Z)‖^2) hσ.le hD
    (hZ Z).2.1 (hZ Z).2.2 hFT hA2 hCr hC1' h1F hρ' (Real.rpow_nonneg hT0 _) hXv
    hb00 hSq hC2 hC3B hKk hPc hRD hCPu hPPs hsT0 hmP0 hc0n hk0n he0' hDn hfric hsmall
  beta_reduce at hL
  have eqL : -∑ h,wLeg Sn h Sn' Z+2*inner ℝ (prodOp (fun _ => Sn) Z) ((nS k:ℝ) • cSum B Z)+
        2*b0*inner ℝ (prodOp (fun _ => Sn) Z) Pz+2*Rise=
      (-∑ h,wLeg Sn h Sn' Z+2*inner ℝ (prodOp (fun _ => Sn) Z) ((nS k:ℝ) • cSum B Z-
        (τ*Kt0*(1/(nS k:ℝ)+εS k+δ+εS k^2/δ+(nS k:ℝ)*εS k^3)) • Z)+
        2*b0*inner ℝ (prodOp (fun _ => Sn) Z) Pz+2*Rise)+
      2*(τ*Kt0*(1/(nS k:ℝ)+εS k+δ+εS k^2/δ+(nS k:ℝ)*εS k^3))*inner ℝ (prodOp (fun _ => Sn) Z) Z := by
    rw [inner_sub_right,real_inner_smul_right _ Z]; ring
  have hFle := mul_le_mul_of_nonneg_right (add_le_add_left hDle (τ*Kt0*((nS k:ℝ)*εS k+1+1/δ)*(7/4:ℝ)^(j-1)*CfT)) hSF
  have hsI : 2*(τ*Kt0*(1/(nS k:ℝ)+εS k+δ+εS k^2/δ+(nS k:ℝ)*εS k^3))*inner ℝ (prodOp (fun _ => Sn) Z) Z ≤
      ξf/2*j*inner ℝ (prodOp (fun _ => Sn) Z) Z := by
    refine mul_le_mul_of_nonneg_right ?_ hI
    have hq : κ*τ/12 ≤ ξf/2 := by linarith only [hξf]
    have h4 := mul_le_mul hq hj4 (by norm_num) (by linarith only [hq,hκτ])
    have e4 : κ*τ/12*4=κ*τ/3 := by ring
    have e3 : a3=κ*τ/144 := ha3d
    linarith only [h4,e4,e3,hsT,hκτ]
  have hξe : -ξf*j*inner ℝ (prodOp (fun _ => Sn) Z) Z+ξf/2*j*inner ℝ (prodOp (fun _ => Sn) Z) Z=
      -(ξf/2)*j*inner ℝ (prodOp (fun _ => Sn) Z) Z := by ring
  rw [eqL]
  linarith only [hL,hFle,hsI,hξe]
  -- the last level: the weight `S_s` (no correction), no rise, `\mathcal J(a)\ge0`
  refine ⟨ed_drop0 (F:=Ss) hed0,?_⟩
  intro i hi Z Rg mL hmL j Pz ρ
  have hj : j ≤ 2*mStar (nS k)+4 := by omega
  have hj4 : (4:ℝ) ≤ j := by exact_mod_cast (show 4 ≤ j by omega)
  have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg _
  have hIs : 0 ≤ inner ℝ (prodOp (fun _ => Ss t) Z) Z := prodOp_psd (fun _ => hSsP) Z
  -- the first line
  have hET : (δb • ((B^(2*R0+4))ᵀ*B^(2*R0+4)))ᵀ=δb • ((B^(2*R0+4))ᵀ*B^(2*R0+4)) := by
    rw [transpose_smul,transpose_mul,transpose_transpose]
  have hτK1δ : τ*K1*δr ≤ α0/2 := by
    have e1 : (τ*K1+1)*δr=α0/2 := by rw [hδrd]; field_simp
    have e2 : τ*K1*δr ≤ (τ*K1+1)*δr := by have e : (τ*K1+1)*δr=τ*K1*δr+δr := (by ring); linarith only [e,hδr]
    linarith only [e1,e2]
  have hRWc : τ*K1*(1/(nS k:ℝ)+εS k+δr+εS k^2) ≤ α0 := by
    have e : τ*K1*(1/(nS k:ℝ)+εS k+δr+εS k^2)=τ*K1*(1/(nS k:ℝ)+εS k+εS k^2)+τ*K1*δr := by ring
    rw [e]; linarith only [h6,hτK1δ]
  have hFL := hRW2 (nS k) hNr (MS k) (εS k) (hε0 k) (hs k) hεe0 hR hPt hTEk hTOk Hb _ hHbT hET hHb1 hHb2 heE
    (fun x z => hb_bil p (hε0 k) (hs k) δb (2*R0+4) x z) hτ0.le hττ1 hδr hRWc hτKA t htI Z
  dsimp only at hFL
  have hκrw : k1/12+(1+2*(S.card:ℝ))*((Bs*(Dr*(1+T)^(-(1:ℝ)/6))/2)*(1+Gr^2))+(τ*eE/2)*(1+Bd^2) ≤ k1/4 := by
    have e1 : τ*eE/2*(1+Bd^2)=τ*(δb*eB*(1+Bd^2)/2) := by rw [heEd,abs_of_pos hδb]; ring
    have e2 : τ*(κ/(864*(bp+1)))=k1/12 := by rw [hk1d]; field_simp; ring
    have e3 : τ*(δb*eB*(1+Bd^2)/2) ≤ τ*(κ/(864*(bp+1))) := mul_le_mul_of_nonneg_left hδbE hτ0.le
    linarith only [e1,e2,e3,hTDr]
  have h1F : |inner ℝ (prodOp (fun _ => Ss t) Z) (cSum (DT ν T) Z)+
      ∑ h,wLeg (Ss t) h (mainL ν τ S c d (fun i => ⇑(TE i)) (fun i => ⇑(TO i)) t) Z| ≤
      (k1/2)*j*inner ℝ (prodOp (fun _ => Ss t) Z) Z+
        (3/2:ℝ)^(j-1)*∑ h,(Cr*inner ℝ (legOp (faceBand (n:=nS k) (M:=MS k) Rr) h Z) Z+
          C1'*inner ℝ (legOp (wdiag (n:=nS k) (M:=MS k) (faceWt σ)) h Z) Z) := by
    refine hFL.trans (add_le_add ?_ ?_)
    · have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hκrw (by norm_num : (0:ℝ) ≤ 2))
        (by linarith only [hj4] : (0:ℝ) ≤ j)) hIs
      have e : 2*(k1/4)*j*inner ℝ (prodOp (fun _ => Ss t) Z) Z=(k1/2)*j*inner ℝ (prodOp (fun _ => Ss t) Z) Z := by ring
      linarith only [this,e]
    · refine mul_le_mul_of_nonneg_left (sum_le_sum fun h _ => add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (inner_legOp_mono (fun y => faceWt_bil_mono (min_le_left σr sf) y) h Z) hC1'))
        (pow_nonneg (by norm_num) _)
  -- the insertion
  have hρ0 := hgr (nS k) (MS k) (hε0 k) (hs k) hT0 a τi z happ fl1 fl2 (hBd T hT0) hHh hτi Rg j Z hmL
  have hXv := gd_vec_norm (n:=nS k) (M:=MS k) p T a τi z happ fl1 fl2
  have hρ' : ‖Pz-cSum (DT ν T) Z-cSum (eigMat (gdsym (n:=nS k) (M:=MS k) ν T a τi z)) Z‖ ≤ ρ := hρ0
  -- the readout
  have hRD : ‖τ • symRD (n:=nS k) (M:=MS k) ν T1 S c d fE fO t‖ ≤ τ*KR := by
    rw [norm_smul,Real.norm_of_nonneg hτ0.le]
    exact mul_le_mul_of_nonneg_left (hRDn (nS k) (MS k) (fun i _ => hTEk i) (fun i _ => hTOk i) t htI) hτ0.le
  -- the strict symbol, with the `ζ'`-shift of `\mathcal J(a)\ge0`
  have hP0 := hPP t ht htT b0 hb0 (nS k) hNP (MS k) inferInstance (fun i _ => hTEk i) (fun i _ => hTOk i) j (Ss t) hSsP Z
  have hPPs := level_hPP_shift hSsP Z (ζ':=ζ') (C':=CJ) (R:=RJ) hb00 hCP hCJ hP0
  -- the second line at the last level
  have hw0 : ∀ (W : Matrix (SlabCoord (Site (nS k) (MS k))) (SlabCoord (Site (nS k) (MS k))) ℝ) (h : Fin j),wLeg W h 0 Z=0 := fun W h => by
    simpa using wLeg_smul W h 0 0 Z
  have hJt := hJ t htI τ hτI (fun x hx y => haW t htI τ hτI hτA x hx y) (nS k) h11 (MS k) inferInstance j (Ss t) hSsP
  have hStop : (0:ℝ) ≤ b0*∑ h,(wLeg (Ss t) h (mainJ (n:=nS k) (M:=MS k) ν τ S c d (fun i => ⇑(TE i)) (fun i => ⇑(TO i)) t+
      (ζ' • (1 : Matrix (SlabCoord (Site (nS k) (MS k))) (SlabCoord (Site (nS k) (MS k))) ℝ)+CJ • faceBand (n:=nS k) (M:=MS k) RJ)) Z+wLeg (Ss t) h 0 Z)+0 := by
    rw [add_zero]
    refine mul_nonneg hb00 (sum_nonneg fun h _ => ?_)
    rw [hw0,add_zero,wLeg_add,wLeg_add,wLeg_smul,wLeg_smul]
    have := hJt h Z
    linarith only [this]
  -- the weight
  have hS0 : Ss t+(1/(nS k:ℝ)) • symP (0 : Matrix (SlabCoord (Site (nS k) (MS k))) (SlabCoord (Site (nS k) (MS k))) ℝ)=Ss t := by simp [symP]
  have hS0' : (1/2:ℝ) • (τ • symAt U ν T1 S c d fE fO t+(τ • symAt U ν T1 S c d fE fO t)ᵀ)+(1/(nS k:ℝ)) • symP (0 : Matrix (SlabCoord (Site (nS k) (MS k))) (SlabCoord (Site (nS k) (MS k))) ℝ)=
      (1/2:ℝ) • (τ • symAt U ν T1 S c d fE fO t+(τ • symAt U ν T1 S c d fE fO t)ᵀ) := by simp [symP]
  have hSs7 : ((7/4:ℝ) • (1 : Matrix (SlabCoord (Site (nS k) (MS k))) (SlabCoord (Site (nS k) (MS k))) ℝ)-Ss t).PosSemidef := by
    have h := hup.add (Matrix.PosSemidef.one.smul (by norm_num : (0:ℝ) ≤ 1/4))
    have e : (3/2:ℝ) • (1 : Matrix (SlabCoord (Site (nS k) (MS k))) (SlabCoord (Site (nS k) (MS k))) ℝ)-Ss t+(1/4:ℝ) • 1=(7/4:ℝ) • 1-Ss t := by
      rw [sub_add_eq_add_sub,← add_smul]; norm_num
    rwa [e] at h
  have hSs4 : (Ss t-(1/4:ℝ) • (1 : Matrix (SlabCoord (Site (nS k) (MS k))) (SlabCoord (Site (nS k) (MS k))) ℝ)).PosSemidef := by
    have h := hlo.add (Matrix.PosSemidef.one.smul (by norm_num : (0:ℝ) ≤ 1/4))
    have e : Ss t-(1/2:ℝ) • (1 : Matrix (SlabCoord (Site (nS k) (MS k))) (SlabCoord (Site (nS k) (MS k))) ℝ)+(1/4:ℝ) • 1=Ss t-(1/4:ℝ) • 1 := by
      rw [sub_add,← sub_smul]; norm_num
    rwa [e] at h
  have hW1 : (Ss t+(1/(nS k:ℝ)) • symP (0 : Matrix (SlabCoord (Site (nS k) (MS k))) (SlabCoord (Site (nS k) (MS k))) ℝ))ᵀ=Ss t+(1/(nS k:ℝ)) • symP (0 : Matrix (SlabCoord (Site (nS k) (MS k))) (SlabCoord (Site (nS k) (MS k))) ℝ) := by rw [hS0]; exact hSsT
  have hW2 : (Ss t+(1/(nS k:ℝ)) • symP (0 : Matrix (SlabCoord (Site (nS k) (MS k))) (SlabCoord (Site (nS k) (MS k))) ℝ)).PosSemidef := by rw [hS0]; exact hSsP
  have hW3 : (Ss t+(1/(nS k:ℝ)) • symP (0 : Matrix (SlabCoord (Site (nS k) (MS k))) (SlabCoord (Site (nS k) (MS k))) ℝ)-(1/4:ℝ) • (1 : Matrix (SlabCoord (Site (nS k) (MS k))) (SlabCoord (Site (nS k) (MS k))) ℝ)).PosSemidef := by rw [hS0]; exact hSs4
  have hW4 : ((7/4:ℝ) • (1 : Matrix (SlabCoord (Site (nS k) (MS k))) (SlabCoord (Site (nS k) (MS k))) ℝ)-(Ss t+(1/(nS k:ℝ)) • symP (0 : Matrix (SlabCoord (Site (nS k) (MS k))) (SlabCoord (Site (nS k) (MS k))) ℝ))).PosSemidef := by rw [hS0]; exact hSs7
  have hW5 : ‖Ss t+(1/(nS k:ℝ)) • symP (0 : Matrix (SlabCoord (Site (nS k) (MS k))) (SlabCoord (Site (nS k) (MS k))) ℝ)‖ ≤ 7/4 := by rw [hS0]; exact hSs74
  have hW6 : ‖Ss t+(1/(nS k:ℝ)) • symP (0 : Matrix (SlabCoord (Site (nS k) (MS k))) (SlabCoord (Site (nS k) (MS k))) ℝ)-Ss t‖ ≤ 0 := by rw [hS0,sub_self,norm_zero]
  -- the faces
  have hD : ∀ h,‖legOp (depthFace (n:=nS k) (M:=MS k) (σ/2)) h Z‖^2 ≤
      CF*(∑ l,‖legOp (faceGamma (n:=nS k) (M:=MS k)) l Z‖^2+
        ‖legOp (depthFace (n:=nS k) (M:=MS k) (min bF0 bT)) h (cSum B Z)‖^2) := fun h =>
    (hface (nS k) (MS k) (hε0 k) (hs k) 0 h2n (fun i => (hprof i).trans (min_le_right _ _)) h Z).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (depthFace_mono (min_le_left _ _) h _)) hCF)
  have hFT : ∑ r,‖legOp (depthFace (n:=nS k) (M:=MS k) bT) r (cSum B Z)‖^2 ≤
      ∑ h,‖legOp (depthFace (n:=nS k) (M:=MS k) (min bF0 bT)) h (cSum B Z)‖^2 :=
    sum_le_sum fun h _ => depthFace_mono (min_le_right _ _) h _
  have hSF : 0 ≤ ∑ h,‖legOp (depthFace (n:=nS k) (M:=MS k) (min bF0 bT)) h (cSum B Z)‖^2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  -- the numbers
  have hsT0 : 0 ≤ τ*Kt0*(1/(nS k:ℝ)+εS k+δ+εS k^2/δ+(nS k:ℝ)*εS k^3) :=
    mul_nonneg hτK (by have := hε0 k; have := hδ.le; have := hn0.le; positivity)
  have hsT : τ*Kt0*(1/(nS k:ℝ)+εS k+δ+εS k^2/δ+(nS k:ℝ)*εS k^3) ≤ a3 := by
    have e3 : (nS k:ℝ)*εS k^3 ≤ ℓ1*εS k := by
      have := mul_le_mul_of_nonneg_right (hnε k) (hε0 k)
      have e : (nS k:ℝ)*εS k^3=(nS k:ℝ)*εS k^2*εS k := by ring
      rw [e]; exact this
    have eδ : τ*Kt0*δ ≤ a3/2 := by
      have e1 : (τ*Kt0+1)*δ=a3/2 := by rw [hδd]; field_simp
      have e2 : τ*Kt0*δ ≤ (τ*Kt0+1)*δ := by have e : (τ*Kt0+1)*δ=τ*Kt0*δ+δ := (by ring); linarith only [e,hδ]
      linarith only [e1,e2]
    have m1 := mul_le_mul_of_nonneg_left (show 1/(nS k:ℝ)+εS k+εS k^2/δ+(nS k:ℝ)*εS k^3 ≤
      1/(nS k:ℝ)+εS k+εS k^2/δ+ℓ1*εS k by linarith only [e3]) hτK
    have e : τ*Kt0*(1/(nS k:ℝ)+εS k+δ+εS k^2/δ+(nS k:ℝ)*εS k^3)=
      τ*Kt0*(1/(nS k:ℝ)+εS k+εS k^2/δ+(nS k:ℝ)*εS k^3)+τ*Kt0*δ := by ring
    rw [e]; linarith only [m1,eδ,h5]
  have hT2n : 0 ≤ Real.sqrt 3*T^(-2:ℝ) := mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hT0 _)
  have hk0 : k1/2+Real.sqrt 3*T^(-2:ℝ) ≤ k1 := (add_le_add le_rfl hT2).trans_eq (add_halves k1)
  have hk0n : 0 ≤ k1/2+Real.sqrt 3*T^(-2:ℝ) := add_nonneg (div_nonneg hk1.le zero_le_two) hT2n
  -- `hsmall` with `e=0` and no correction
  have hsm := h9 j hj _ hsT
  have hq1 : 0 ≤ mPB*(2/3)*j*(j*(κeB/(nS k:ℝ)*(7/4:ℝ)^(j-1))*4^j) :=
    mul_nonneg (mul_nonneg (mul_nonneg hmPB0 (by norm_num)) hj0) (mul_nonneg (mul_nonneg hj0
      (mul_nonneg (div_nonneg hκeB hn0.le) (pow_nonneg (by norm_num) _))) (pow_nonneg (by norm_num) _))
  have hq2 : 0 ≤ cc*(4*j) := mul_nonneg hcc.le (by linarith only [hj4])
  have hq3 : 2*b0*(k1/2+Real.sqrt 3*T^(-2:ℝ))*j ≤ 2*bp*k1*j*(1+j*(κeB/(nS k:ℝ)*(7/4:ℝ)^(j-1))*4^j) := by
    have a1 : 2*b0*(k1/2+Real.sqrt 3*T^(-2:ℝ))*j ≤ 2*b0*k1*j :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk0 (by linarith only [hb00])) hj0
    have a0 : 2*b0*k1*j ≤ 2*bp*k1*j :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbb (by norm_num)) hk1.le) hj0
    have a2 : 0 ≤ 2*bp*k1*j*(j*(κeB/(nS k:ℝ)*(7/4:ℝ)^(j-1))*4^j) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [hbp]) hk1.le) hj0) (mul_nonneg (mul_nonneg hj0
        (mul_nonneg (div_nonneg hκeB hn0.le) (pow_nonneg (by norm_num) _))) (pow_nonneg (by norm_num) _))
    have e : 2*bp*k1*j*(1+j*(κeB/(nS k:ℝ)*(7/4:ℝ)^(j-1))*4^j)=2*bp*k1*j+2*bp*k1*j*(j*(κeB/(nS k:ℝ)*(7/4:ℝ)^(j-1))*4^j) := by ring
    rw [e]; linarith only [a1,a0,a2]
  have hsmall : mP*(2/3)*j*(j*(0*(7/4:ℝ)^(j-1))*4^j)+τ*Kt0*(1/(nS k:ℝ)+εS k+δ+εS k^2/δ+(nS k:ℝ)*εS k^3)*(4*j)+
      (0+0/(nS k:ℝ))*(4*j)+2*b0*(k1/2+Real.sqrt 3*T^(-2:ℝ))*j*(1+j*(0*(7/4:ℝ)^(j-1))*4^j) ≤ (mP*(2/3)-ξf)*j := by
    have e1 : mP*(2/3)*j*(j*(0*(7/4:ℝ)^(j-1))*4^j)=0 := by ring
    have e2 : (0+0/(nS k:ℝ))*(4*j)=0 := by simp
    have e3 : 2*b0*(k1/2+Real.sqrt 3*T^(-2:ℝ))*j*(1+j*(0*(7/4:ℝ)^(j-1))*4^j)=2*b0*(k1/2+Real.sqrt 3*T^(-2:ℝ))*j := by ring
    have hmj : (mPB*(2/3)-ξf)*j ≤ (mP*(2/3)-ξf)*j :=
      mul_le_mul_of_nonneg_right (by linarith only [hmPle]) hj0
    rw [e1,e2,e3]; linarith only [hsm,hq1,hq2,hq3,hmj]
  -- `hfric`
  have hP1 : 0 ≤ (CPu*Real.exp (σ*(max Rb RP))+C2*Real.exp (σ*Rc)+C3B)*CF :=
    mul_nonneg (add_nonneg (add_nonneg (mul_nonneg hCPu (Real.exp_pos _).le) (mul_nonneg hC2 (Real.exp_pos _).le)) hC3B) hCF
  have hP2 : 0 ≤ (Cr*Real.exp (σ*Rr)+C1')*CF := mul_nonneg (add_nonneg (mul_nonneg hCr (Real.exp_pos _).le) hC1') hCF
  have hPt : 0 ≤ (CPt*Real.exp (σ*(max RJ RP))+0*Real.exp (σ*Rc)+0)*CF :=
    mul_nonneg (by have := mul_nonneg hCPt (Real.exp_pos (σ*(max RJ RP))).le; linarith only [this,
      (by ring : (0:ℝ)*Real.exp (σ*Rc)=0)]) hCF
  have h32 : (3/2:ℝ)^(j-1) ≤ (7/4:ℝ)^(j-1) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h74 : (0:ℝ) ≤ (7/4:ℝ)^(j-1) := pow_nonneg (by norm_num) _
  have hDle : (7/4:ℝ)^(j-1)*(CPt*Real.exp (σ*(max RJ RP))+0*Real.exp (σ*Rc)+0)*CF+
      2*b0*((3/2:ℝ)^(j-1)*((Cr*Real.exp (σ*Rr)+C1')*CF)) ≤ D0*(7/4:ℝ)^(j-1) := by
    have e : D0*(7/4:ℝ)^(j-1)=(7/4:ℝ)^(j-1)*((CPuB*Real.exp (σ*(max Rb RP))+C2B*Real.exp (σ*Rc)+C3BB)*CF)+
        2*bp*((7/4:ℝ)^(j-1)*((Cr*Real.exp (σ*Rr)+C1')*CF))+
        (7/4:ℝ)^(j-1)*(CPtB*Real.exp (σ*(max RJ RP))+0*Real.exp (σ*Rc)+0)*CF := by rw [hD0d,hD0ad]; ring
    have hP1B : 0 ≤ (CPuB*Real.exp (σ*(max Rb RP))+C2B*Real.exp (σ*Rc)+C3BB)*CF :=
      mul_nonneg (add_nonneg (add_nonneg (mul_nonneg hCPuB (Real.exp_pos _).le) (mul_nonneg hC2B (Real.exp_pos _).le)) hC3BB) hCF
    have a1 := mul_nonneg h74 hP1B
    have a2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h32 hP2) (by linarith only [hb00] : (0:ℝ) ≤ 2*b0)
    have a3' : 2*b0*((7/4:ℝ)^(j-1)*((Cr*Real.exp (σ*Rr)+C1')*CF)) ≤ 2*bp*((7/4:ℝ)^(j-1)*((Cr*Real.exp (σ*Rr)+C1')*CF)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbb (by norm_num)) (mul_nonneg h74 hP2)
    have a4 : (7/4:ℝ)^(j-1)*(CPt*Real.exp (σ*(max RJ RP))+0*Real.exp (σ*Rc)+0)*CF ≤
        (7/4:ℝ)^(j-1)*(CPtB*Real.exp (σ*(max RJ RP))+0*Real.exp (σ*Rc)+0)*CF := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ h74) hCF
      have := mul_le_mul_of_nonneg_right hCPtB' (Real.exp_pos (σ*(max RJ RP))).le
      linarith only [this]
    rw [e]; linarith only [a1,a2,a3',a4]
  have hDn0 : 0 ≤ (7/4:ℝ)^(j-1)*(CPt*Real.exp (σ*(max RJ RP))+0*Real.exp (σ*Rc)+0)*CF+
      2*b0*((3/2:ℝ)^(j-1)*((Cr*Real.exp (σ*Rr)+C1')*CF)) := by
    have a1 : 0 ≤ (7/4:ℝ)^(j-1)*(CPt*Real.exp (σ*(max RJ RP))+0*Real.exp (σ*Rc)+0)*CF := by
      rw [mul_assoc]; exact mul_nonneg h74 hPt
    have a2 : 0 ≤ 2*b0*((3/2:ℝ)^(j-1)*((Cr*Real.exp (σ*Rr)+C1')*CF)) :=
      mul_nonneg (by linarith only [hb00]) (mul_nonneg (pow_nonneg (by norm_num) _) hP2)
    linarith only [a1,a2]
  have hA1 : τ*Kt0*((nS k:ℝ)*εS k+1+1/δ)*(7/4:ℝ)^(j-1)*CfT*j*4^(j-1) ≤
      τ*Kt0*(1+1/δ)*CfT*((nS k:ℝ)*εS k+1)*(7/4:ℝ)^(j-1)*j*4^(j-1) := by
    have hq : 0 ≤ (7/4:ℝ)^(j-1)*j*4^(j-1) := mul_nonneg (mul_nonneg h74 hj0) (pow_nonneg (by norm_num) _)
    have hne : 0 ≤ (nS k:ℝ)*εS k := mul_nonneg hn0.le (hε0 k)
    have h1d : 0 ≤ 1/δ := by have := hδ.le; positivity
    have a1 : (nS k:ℝ)*εS k+1+1/δ ≤ (1+1/δ)*((nS k:ℝ)*εS k+1) := by
      have h := mul_nonneg h1d hne
      have e : (1+1/δ)*((nS k:ℝ)*εS k+1)=(nS k:ℝ)*εS k+1+1/δ+1/δ*((nS k:ℝ)*εS k) := by ring
      linarith only [h,e]
    have a2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a1 hτK) (mul_nonneg hCfT hq)
    have e1 : τ*Kt0*((nS k:ℝ)*εS k+1+1/δ)*(7/4:ℝ)^(j-1)*CfT*j*4^(j-1)=
      τ*Kt0*((nS k:ℝ)*εS k+1+1/δ)*(CfT*((7/4:ℝ)^(j-1)*j*4^(j-1))) := by ring
    have e2 : τ*Kt0*(1+1/δ)*CfT*((nS k:ℝ)*εS k+1)*(7/4:ℝ)^(j-1)*j*4^(j-1)=
      τ*Kt0*((1+1/δ)*((nS k:ℝ)*εS k+1))*(CfT*((7/4:ℝ)^(j-1)*j*4^(j-1))) := by ring
    rw [e1,e2]; exact a2
  obtain ⟨hfric,hDn⟩ := h10 j hj _ _ hDn0 hDle hA1
  -- `level_full` with `K_c=C_m=0`
  have hne : 0 ≤ (nS k:ℝ)*εS k := mul_nonneg hn0.le (hε0 k)
  have hA2 : 0 ≤ τ*Kt0*((nS k:ℝ)*εS k+1+1/δ)*(7/4:ℝ)^(j-1)*CfT :=
    mul_nonneg (mul_nonneg (mul_nonneg hτK (by have := hδ.le; positivity)) h74) hCfT
  have hKk : ∑ h,wLeg (Ss t+(1/(nS k:ℝ)) • symP (0 : Matrix (SlabCoord (Site (nS k) (MS k))) (SlabCoord (Site (nS k) (MS k))) ℝ)) h (Bᵀ*(0 : Matrix (SlabCoord (Site (nS k) (MS k))) (SlabCoord (Site (nS k) (MS k))) ℝ)+0*B-(1/(nS k:ℝ)) • symP (0 : Matrix (SlabCoord (Site (nS k) (MS k))) (SlabCoord (Site (nS k) (MS k))) ℝ)) Z+
      2*b0*∑ h,wLeg (Ss t) h (0 : Matrix (SlabCoord (Site (nS k) (MS k))) (SlabCoord (Site (nS k) (MS k))) ℝ) Z ≤
      ∑ h,wLeg (Ss t+(1/(nS k:ℝ)) • symP (0 : Matrix (SlabCoord (Site (nS k) (MS k))) (SlabCoord (Site (nS k) (MS k))) ℝ)) h (0 : Matrix (SlabCoord (Site (nS k) (MS k))) (SlabCoord (Site (nS k) (MS k))) ℝ) Z+(1/(nS k:ℝ))*0*∑ h,wLeg (Ss t+(1/(nS k:ℝ)) • symP (0 : Matrix (SlabCoord (Site (nS k) (MS k))) (SlabCoord (Site (nS k) (MS k))) ℝ)) h 1 Z+
        2*b0*(j*(j*(7/4:ℝ)^(j-1)*0*‖(0 : Matrix (SlabCoord (Site (nS k) (MS k))) (SlabCoord (Site (nS k) (MS k))) ℝ)‖*‖Z‖^2)) := by
    have em : Bᵀ*(0 : Matrix (SlabCoord (Site (nS k) (MS k))) (SlabCoord (Site (nS k) (MS k))) ℝ)+0*B-(1/(nS k:ℝ)) • symP (0 : Matrix (SlabCoord (Site (nS k) (MS k))) (SlabCoord (Site (nS k) (MS k))) ℝ)=0 := by simp [symP]
    rw [em]; simp only [hw0,sum_const_zero,mul_zero,zero_mul,add_zero,le_refl]
  have hPc : ∑ h,wLeg (Ss t+(1/(nS k:ℝ)) • symP (0 : Matrix (SlabCoord (Site (nS k) (MS k))) (SlabCoord (Site (nS k) (MS k))) ℝ)) h (0 : Matrix (SlabCoord (Site (nS k) (MS k))) (SlabCoord (Site (nS k) (MS k))) ℝ) Z ≤
      ∑ h,wLeg (Ss t+(1/(nS k:ℝ)) • symP (0 : Matrix (SlabCoord (Site (nS k) (MS k))) (SlabCoord (Site (nS k) (MS k))) ℝ)) h ((0:ℝ) • (1 : Matrix (SlabCoord (Site (nS k) (MS k))) (SlabCoord (Site (nS k) (MS k))) ℝ)+(0:ℝ) • faceBand (n:=nS k) (M:=MS k) Rc+
        (0:ℝ) • wdiag (n:=nS k) (M:=MS k) (faceWt σ)) Z := by
    simp only [zero_smul,add_zero,le_refl]
  have hL := level_full (j:=j) (Ss:=Ss t) (Sn:=Ss t+(1/(nS k:ℝ)) • symP (0 : Matrix (SlabCoord (Site (nS k) (MS k))) (SlabCoord (Site (nS k) (MS k))) ℝ))
    (Sn':=(1/2:ℝ) • (τ • symAt U ν T1 S c d fE fO t+(τ • symAt U ν T1 S c d fE fO t)ᵀ)+(1/(nS k:ℝ)) • symP (0 : Matrix (SlabCoord (Site (nS k) (MS k))) (SlabCoord (Site (nS k) (MS k))) ℝ))
    (B:=B) (Kc:=0) (Kc':=0) (Cm:=0) (P:=0) (Rise:=0) (E2:=0) (κ':=0) (c0:=0) (C2:=0) (C3:=0) (R2:=Rc)
    Z Pz hW1 hSsP hlo hup hSs7 hW2 hW3 hW4
    hSs74 hW5 hW6 (fun h => ‖legOp (depthFace (n:=nS k) (M:=MS k) (min bF0 bT)) h (cSum B Z)‖^2) hσ.le hD
    (hZ0 Z).2.1 (hZ0 Z).2.2 hFT hA2 hCr hC1' h1F hρ' (Real.rpow_nonneg hT0 _) hXv
    hb00 hStop le_rfl le_rfl hKk hPc hRD hCPt hPPs hsT0 hmP0 (by simp) hk0n le_rfl hDn hfric hsmall
  rw [hS0,hS0'] at hL
  have eqL : -∑ h,wLeg (Ss t) h ((1/2:ℝ) • (τ • symAt U ν T1 S c d fE fO t+(τ • symAt U ν T1 S c d fE fO t)ᵀ)) Z+
        2*inner ℝ (prodOp (fun _ => Ss t) Z) ((nS k:ℝ) • cSum B Z)+2*b0*inner ℝ (prodOp (fun _ => Ss t) Z) Pz=
      (-∑ h,wLeg (Ss t) h ((1/2:ℝ) • (τ • symAt U ν T1 S c d fE fO t+(τ • symAt U ν T1 S c d fE fO t)ᵀ)) Z+
        2*inner ℝ (prodOp (fun _ => Ss t) Z) ((nS k:ℝ) • cSum B Z-
        (τ*Kt0*(1/(nS k:ℝ)+εS k+δ+εS k^2/δ+(nS k:ℝ)*εS k^3)) • Z)+
        2*b0*inner ℝ (prodOp (fun _ => Ss t) Z) Pz+2*0)+
      2*(τ*Kt0*(1/(nS k:ℝ)+εS k+δ+εS k^2/δ+(nS k:ℝ)*εS k^3))*inner ℝ (prodOp (fun _ => Ss t) Z) Z := by
    rw [inner_sub_right,real_inner_smul_right _ Z]; ring
  have hFle := mul_le_mul_of_nonneg_right (add_le_add_left hDle (τ*Kt0*((nS k:ℝ)*εS k+1+1/δ)*(7/4:ℝ)^(j-1)*CfT)) hSF
  have hsI : 2*(τ*Kt0*(1/(nS k:ℝ)+εS k+δ+εS k^2/δ+(nS k:ℝ)*εS k^3))*inner ℝ (prodOp (fun _ => Ss t) Z) Z ≤
      ξf/2*j*inner ℝ (prodOp (fun _ => Ss t) Z) Z := by
    refine mul_le_mul_of_nonneg_right ?_ hIs
    have hq : κ*τ/12 ≤ ξf/2 := by linarith only [hξf]
    have h4 := mul_le_mul hq hj4 (by norm_num) (by linarith only [hq,hκτ])
    have e4 : κ*τ/12*4=κ*τ/3 := by ring
    have e3 : a3=κ*τ/144 := ha3d
    linarith only [h4,e4,e3,hsT,hκτ]
  have hξe : -ξf*j*inner ℝ (prodOp (fun _ => Ss t) Z) Z+ξf/2*j*inner ℝ (prodOp (fun _ => Ss t) Z) Z=
      -(ξf/2)*j*inner ℝ (prodOp (fun _ => Ss t) Z) Z := by ring
  have hz : 2*b0*((7/4:ℝ)^j*‖Z‖*ρ+j*0*(7/4:ℝ)^(j-1)*‖Z‖*‖Pz‖)+2*0+2*b0*(j*(j*(7/4:ℝ)^(j-1)*0*‖(0 : Matrix (SlabCoord (Site (nS k) (MS k))) (SlabCoord (Site (nS k) (MS k))) ℝ)‖*‖Z‖^2))+
      j*(j*(7/4:ℝ)^(j-1)*0*(τ*KR)*‖Z‖^2)=2*b0*((7/4:ℝ)^j*‖Z‖*ρ) := by ring
  rw [eqL]
  linarith only [hL,hFle,hsI,hξe,hz]


set_option maxHeartbeats 1600000 in
/-- **`level_slab_seq` at a fixed insertion coefficient** `b_0\in[b_-,b_+]` (the constant sequence). -/
theorem level_slab {ν : ℝ} (p : 0<ν) {e0 : ℝ} (he0 : 3*e0<ν^4) (he0p : 0<e0) {ι : Type} [DecidableEq ι]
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
    (R0 : ℕ) {A : ℝ} (hA : 0 ≤ A) {b0 : ℝ} (hb0 : b0 ∈ Set.Icc bm bp)
    (nS MS : ℕ → ℕ) [∀ k,NeZero (MS k)] (εS : ℕ → ℝ) (hn : Tendsto nS atTop atTop) {Am : ℝ} (hAm : 0 ≤ Am)
    (hM : ∀ k,(nS k:ℝ) ≤ Am*MS k) (hε0 : ∀ k,0 ≤ εS k) (hs : ∀ k,3*εS k<ν^4) (hε : Tendsto εS atTop (𝓝 0))
    {ℓ1 : ℝ} (hnε : ∀ k,(nS k:ℝ)*εS k^2 ≤ ℓ1) :
    ∃ τ ξ : ℝ,0<τ ∧ τ ≤ 1 ∧ 0<ξ ∧ ∃ Cn δb KH : ℝ,0 ≤ KH ∧ 0<δb ∧ δb*driftCost ν 1^(2*(2*R0+4)) ≤ κ/432 ∧
    ∀ᶠ T in atTop,0 ≤ T ∧
    ∃ K δ Cf D0 κe KX bF Bd κg τ₀ Qg : ℝ,0 ≤ K ∧ 0<δ ∧ 0 ≤ Cf ∧ 0 ≤ D0 ∧ 0 ≤ κe ∧ 0 ≤ KX ∧ 0<bF ∧
      0 ≤ Bd ∧ 0 ≤ κg ∧ 0<τ₀ ∧ 0 ≤ Qg ∧
    ∀ {ι' : Type} [Fintype ι'] (Hh : ℝ) (a τi : ι' → ℝ) (z : ι' → ℤ × ℤ),
      (∀ (s : Bool) (k : SlabWave),‖dT ν T k s-∑ i,(a i:ℂ)*Complex.exp (Complex.I*(τi i*(waveSign s*om ν k)))*
        (fourier (z i).1 k.2.1*fourier (z i).2 k.2.2)‖ ≤ T^(-2:ℝ)) →
      (∃ ρ : ι' ≃ ι',∀ i,a (ρ i)=a i ∧ τi (ρ i)=τi i ∧ z (ρ i)=(-(z i).1,(z i).2)) →
      (∃ ρ : ι' ≃ ι',∀ i,a (ρ i)=a i ∧ τi (ρ i)=τi i ∧ z (ρ i)=((z i).1,-(z i).2)) →
      0 ≤ Hh → (∀ i,|τi i| ≤ Hh) →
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
      let Kc := fun t => (12*b0) • ∑ r,posJ (n:=nS k) (M:=MS k)
          (fun x => phiW τ S c d t (r 0) x*phiW τ S c d t (r 1) x*phiW τ S c d t (r 2) x)*Hr r
      let Kc' := fun t => (12*b0) • ∑ r,posJ (n:=nS k) (M:=MS k)
          (fun x => phiWt τ T1 S c d t (r 0) x*phiW τ S c d t (r 1) x*phiW τ S c d t (r 2) x+
            phiW τ S c d t (r 0) x*phiWt τ T1 S c d t (r 1) x*phiW τ S c d t (r 2) x+
            phiW τ S c d t (r 0) x*phiW τ S c d t (r 1) x*phiWt τ T1 S c d t (r 2) x)*Hr r
      let Cm := fun t => ∑ r,posJ (n:=nS k) (M:=MS k)
          (fun x => phiW τ S c d t (r 0) x*phiW τ S c d t (r 1) x*phiW τ S c d t (r 2) x)*
            (perGen ν (nS k) (MS k)*Hr r-Hr r*perGen ν (nS k) (MS k))
      (∀ t ∈ Set.Icc 0 T0,t ≠ T1 → (Ss t+(1/(nS k:ℝ)) • symP (Kc t)).PosSemidef ∧ ‖Ss t‖ ≤ 7/4 ∧
        ‖Ss t+(1/(nS k:ℝ)) • symP (Kc t)‖ ≤ 7/4 ∧ ‖Ss t+(1/(nS k:ℝ)) • symP (Kc t)-Ss t‖ ≤ κe/(nS k:ℝ)) ∧
      ∀ t ∈ Set.Ioo 0 T0,t ≠ T1 →
      let Sn := Ss t+(1/(nS k:ℝ)) • symP (Kc t)
      let Sn' := (1/2:ℝ) • (τ • symAt U ν T1 S c d fE fO t+(τ • symAt U ν T1 S c d fE fO t)ᵀ)+
        (1/(nS k:ℝ)) • symP (Kc' t)
      EDeriv (fun t => Ss t+(1/(nS k:ℝ)) • symP (Kc t)) Sn' t ∧ Snᵀ=Sn ∧
      (∀ i ≤ mStar (nS k),∀ (Z : Ten (SlabCoord (Site (nS k) (MS k))) (2*i+4)),
      ∀ (Rise Rs Er Esw : ℝ),|Rise-Rs| ≤ Esw →
        Rs ≤ b0*inner ℝ Z ((∫ t' in (0)..T,retG (Ss t) (energyDriftMatrix U)ᵀ U i t') Z)+Er →
      ∀ (Rg : ℕ) {mL : ℝ},(∀ h l,‖legOp (layerP (M:=MS k) l) h Z‖ ≤ mL) →
      let j := 2*i+4
      let Pz := grP U Hh a τi z j Z
      let ρ := j*(∑ i,|a i|)*(j*((rootShiftC ν (εS k)+Qg*Real.exp (2*Hh*κg)*Real.exp (-τ₀*Rg))*(2*Hh) * ‖Z‖+
          2*(2*Rg+2)*mL))+j*(Bd+T^(-2:ℝ))*Hh * ‖cSum (perGen ν (nS k) (MS k)) Z‖
      let e := κe/(nS k:ℝ);
      -∑ h,wLeg Sn h Sn' Z+2*inner ℝ (prodOp (fun _ => Sn) Z) ((nS k:ℝ) • cSum B Z)+
          2*b0*inner ℝ (prodOp (fun _ => Sn) Z) Pz+2*Rise ≤
        -ξ*j*inner ℝ (prodOp (fun _ => Sn) Z) Z+
          (τ*K*(nS k*εS k+1+1/δ)*(7/4:ℝ)^(j-1)*Cf+D0*(7/4:ℝ)^(j-1))*
            (∑ h,‖legOp (depthFace (n:=nS k) (M:=MS k) bF) h (cSum B Z)‖^2)+
          2*b0*((7/4:ℝ)^j * ‖Z‖ * ρ+j*e*(7/4:ℝ)^(j-1) * ‖Z‖ * ‖Pz‖)+2*(Er+Esw)+
          2*b0*(j*(j*(7/4:ℝ)^(j-1)*e * ‖(6:ℝ) • (Cm t)‖ * ‖Z‖^2))+j*(j*(7/4:ℝ)^(j-1)*e*KX * ‖Z‖^2)) ∧
      (EDeriv Ss ((1/2:ℝ) • (τ • symAt U ν T1 S c d fE fO t+(τ • symAt U ν T1 S c d fE fO t)ᵀ)) t ∧
      ∀ i ≤ mStar (nS k),∀ (Z : Ten (SlabCoord (Site (nS k) (MS k))) (2*i+4)),
      ∀ (Rg : ℕ) {mL : ℝ},(∀ h l,‖legOp (layerP (M:=MS k) l) h Z‖ ≤ mL) →
      let j := 2*i+4
      let Pz := grP U Hh a τi z j Z
      let ρ := j*(∑ i,|a i|)*(j*((rootShiftC ν (εS k)+Qg*Real.exp (2*Hh*κg)*Real.exp (-τ₀*Rg))*(2*Hh) * ‖Z‖+
          2*(2*Rg+2)*mL))+j*(Bd+T^(-2:ℝ))*Hh * ‖cSum (perGen ν (nS k) (MS k)) Z‖;
      -∑ h,wLeg (Ss t) h ((1/2:ℝ) • (τ • symAt U ν T1 S c d fE fO t+(τ • symAt U ν T1 S c d fE fO t)ᵀ)) Z+
          2*inner ℝ (prodOp (fun _ => Ss t) Z) ((nS k:ℝ) • cSum B Z)+
          2*b0*inner ℝ (prodOp (fun _ => Ss t) Z) Pz ≤
        -ξ*j*inner ℝ (prodOp (fun _ => Ss t) Z) Z+
          (τ*K*(nS k*εS k+1+1/δ)*(7/4:ℝ)^(j-1)*Cf+D0*(7/4:ℝ)^(j-1))*
            (∑ h,‖legOp (depthFace (n:=nS k) (M:=MS k) bF) h (cSum B Z)‖^2)+
          2*b0*((7/4:ℝ)^j * ‖Z‖ * ρ)) :=
  level_slab_seq p he0 he0p S TE TO hT hBT T0 hc hbe hκ hbm hbmp H R0 hA (fun _ => b0) (fun _ => hb0)
    nS MS εS hn hAm hM hε0 hs hε hnε

end SlabHeat3D
