import SlabHeat3D.M4DirLevelRet

/-!
# M4, le:dir-return second line for the concrete weight, as a symbol shift

`ret2_concreteS` followed by `ret2_symbol`: the second-line error is
`\sum_hW_h(ζ'I+C'E_{\max(R_3,R,R_2+1)})` with explicit `ζ'`, `C'` (`ret2_concreteSym`).
-/

namespace SlabHeat3D
open Finset Matrix EulerSum Tensor FejerHolder FiniteMin
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 4000000 in
/-- **The concrete second line as a symbol shift.** -/
theorem ret2_concreteSym {ν : ℝ} (p : 0<ν) {ι : Type} [DecidableEq ι] (S : Finset ι) (TE TO : ι → C(SlabWave,ℝ))
    (hT : ∀ i ∈ S,TE i ∈ trigAlg ∧ TO i ∈ trigAlg ∧ (∀ k,TE i (-k)=TE i k) ∧ ∀ k,TO i (-k)=-TO i k)
    {T1 : ℝ} (T0 : ℝ) {c d : ι → ℝ × ℝ → ℝ} (hc : ∀ i,PieceSmooth T1 (c i) ∧ PieceSmooth T1 (d i))
    (R0 : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    ∃ Gw Lg D K c0 Q t0 La mr Cx κ β0 : ℝ,0 ≤ Gw ∧ 0 ≤ Lg ∧ 0 ≤ D ∧ 0 ≤ K ∧ 0<c0 ∧ 0 ≤ Q ∧ 0<t0 ∧ 0 ≤ La ∧
    0 < mr ∧ 0 ≤ Cx ∧ 0 ≤ κ ∧ 0 ≤ β0 ∧ ∃ L G σ Pφ : ℝ,0 ≤ L ∧ 0 ≤ G ∧ 0 ≤ σ ∧ 0 ≤ Pφ ∧
    ∀ {T : ℝ},0 ≤ T → ∀ {ζ : ℝ},0<ζ → ∃ R N : ℕ,∃ C : ℝ,0 ≤ C ∧
      ∀ n ≥ N,∀ M (_ : NeZero M) {Nr : ℕ},2*Nr<n+1 → 2*Nr<M → 0<n →
      ∀ {fE fO : ι → ℤ → Face M → ℝ},(∀ i,PtSum A R0 (fE i) ∧ PtSum A R0 (fO i)) →
      (∀ i ∈ S,KLoc R0 A (fE i) ∧ KLoc R0 A (fO i)) →
      (∀ i ∈ S,∀ k : SlabGrid n M,perHat (wrapP (fE i)) k=TE i (gwv k)) →
      (∀ i ∈ S,∀ k : SlabGrid n M,perHat (wrapP (fO i)) k=-Complex.I*TO i (gwv k)) →
      ∀ t ∈ Set.Icc 0 T0,∀ τ ∈ Set.Icc (0:ℝ) 1,
      ∀ {Sw : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ},Sw.PosSemidef →
      ∀ (S0 : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) {σ₁ : ℝ},0 ≤ σ₁ →
      ‖Sw‖ ≤ σ₁ → ‖S0‖ ≤ σ₁ → ‖∑ r,posJ (phiW τ S c d t r)*PW (freeRoot n M p) S fE fO r‖ ≤ σ₁ →
      ∀ (S00 : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) {m0 : ℝ},0 ≤ m0 → ‖S00‖ ≤ σ₁ →
      ∀ {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<ν^4),
      (∀ t,0 ≤ t → t ≤ T → ∀ x y,|lineM (hartreeEnergyRoot n M p zero_le_one hε hs)⁻¹ ((S0-S00)*
        oneLegMat (hartreeEnergyRoot n M p zero_le_one hε hs) t) x y| ≤ m0*markDecay t) → ∀ (Nb : ℕ) (cb : ℕ → ℝ) {Kc η : ℝ},0<η → (∀ l,|cb l| ≤ Kc) →
      Sw-S0=∑ l ∈ range Nb,cb l • faceHM (energyDriftMatrix (hartreeEnergyRoot n M p zero_le_one hε hs))ᵀ l →
      ∀ (R2 R3 i : ℕ) {θ : ℝ},0<θ → ∀ (Z : Ten (SlabCoord (Site n M)) (2*i+4)),
      let U := hartreeEnergyRoot n M p zero_le_one hε hs
      let cW := 2*Nb*((β0+1)^Nb*(1/ν))^2
      let Cf := 2*Nb*(Kc/2)^2*(2*(2*(Cx*(κ+1)^Nb))^2*faceC (2*mr))
      ∃ Y : Fin (2*i+4) → Ten (SlabCoord (Site n M)) (2*i+4),
        (∀ h W,wLeg Sw h W Z=inner ℝ (Y h) (legOp W h (Y h))) ∧ (∀ h,‖Y h‖^2=wLeg Sw h 1 Z) ∧
        |inner ℝ ((∫ t in (0)..T,retG Sw (energyDriftMatrix U)ᵀ U i t) Z) Z-
          6*∑ h,(∑ r : Fin 3 → Option ({i // i ∈ S} × Bool),inner ℝ (legOp (quantSymC (n:=n) (M:=M)
            (fun _ : Unit => fun x => phiW τ S c d t (r 0) x*phiW τ S c d t (r 1) x*phiW τ S c d t (r 2) x)
              (fun _ s k => jLim ν (fun l => gW ν S (fun i => TE i) (fun i => TO i) (r l)) s k)) h (Y h)) (Y h)+
            inner ℝ (Y h) (legOp (∑ r : Fin 3 → Option ({i // i ∈ S} × Bool),posJ (fun x => phiW τ S c d t (r 0) x*phiW τ S c d t (r 1) x*phiW τ S c d t (r 2) x)*
              (perGen ν n M*HmC ν (c3 ν (fun l b => rcw (gW ν S (fun i => TE i) (fun i => TO i) (r l) b)) T)-
                HmC ν (c3 ν (fun l b => rcw (gW ν S (fun i => TE i) (fun i => TO i) (r l) b)) T)*perGen ν n M)) h (Y h)))| ≤
        ∑ h,wLeg Sw h ((6*(T*((3*((1/ν)^2*σ₁)^2*((1/ν)^2*‖S00-∑ r,posJ (phiW τ S c d t r)*PW (freeRoot n M p) S fE fO r‖))+((Fintype.card (Option ({i // i ∈ S} × Bool))*((L/n)*La*(2/t0)*(2*(1+1/(t0/2)))^3*σ*(1/ν)))*(3*(Fintype.card (Option ({i // i ∈ S} × Bool))*G*((1/ν)^2*σ))^2)))+((Fintype.card (Option ({i // i ∈ S} × Bool)):ℝ)^3*G^3)*T*(epsW ν σ*rootShiftC ν ε*(1+T)+Q*Real.exp (T*K)*(1+T)*Real.exp (-c0*R2))+(39*m0*((1/ν)^2*σ₁)^2)+T*(3*((1/ν)^2*σ₁)^2/2*(η*cW+Cf*Real.exp (-(2*mr)*R3)/η))+(Fintype.card (Fin 3 → Option ({i // i ∈ S} × Bool)):ℝ)*((1/2)*(T*(rate3 ν Gw Lg T Nr))*Pφ)+ζ+D*(1+T)^(-(1:ℝ)/6)+θ)) •
          (1 : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)+(6*(T*(3*((1/ν)^2*σ₁)^2/2*(Cf/η))+C+(((Fintype.card (Option ({i // i ∈ S} × Bool)):ℝ)^3*G^3)*T*(2*((1/ν)^2*σ)^3))^2*(2*R2+2)/(4*θ))) •
          faceBand (n:=n) (M:=M) (max R3 (max R (R2+1)))) Z := by
  classical
  obtain ⟨Gw,Lg,D,K,c0,Q,t0,La,mr,Cx,κ,β0,hGw,hLg,hD0,hK,hc0,hQ,ht0,hLa,hm,hCx,hκ,hβ0,L,G,σ,hL,hG,hσ,hR⟩ :=
    ret2_concreteS p S TE TO hT T0 hc R0 hA
  obtain ⟨L',G',hL',hG',hφ⟩ := phiW_ok S T0 hc
  refine ⟨Gw,Lg,D,K,c0,Q,t0,La,mr,Cx,κ,β0,hGw,hLg,hD0,hK,hc0,hQ,ht0,hLa,hm,hCx,hκ,hβ0,L,G,σ,G'^3,hL,hG,hσ,by positivity,
    fun {T} hT {ζ} hζ => ?_⟩
  obtain ⟨R,N,C,hC0,hRN⟩ := hR hT hζ
  refine ⟨R,N,C,hC0,fun n hn M _ Nr h1 h2 hn0 fE fO hP hKl pE pO t ht τ hτ Sw hS S0 σ₁ hσ₁
    hSn hS0 hS₁ S00 m0 hm0 hS00 ε hε hs hDe Nb cb Kc η hη hcb hSe R2 R3 i θ hθ Z => ?_⟩
  intro U cW Cf
  obtain ⟨Y,hY,hY2,hb⟩ := hRN n hn M ‹_› h1 h2 hn0 hP hKl pE pO t ht τ hτ hS S0 hσ₁ hSn hS0 hS₁ S00 hm0 hS00 hε hs hDe
    Nb cb hη hcb hSe R2 R3 i Z
  refine ⟨Y,hY,hY2,?_⟩
  have hp : ∀ (r : Fin 3 → Option ({i // i ∈ S} × Bool)) h,
      ‖legOp (posJ (fun x => phiW τ S c d t (r 0) x*phiW τ S c d t (r 1) x*phiW τ S c d t (r 2) x)) h (Y h)‖ ≤
        G'^3*‖Y h‖ := fun r h => by
    refine (legOp_opn _ _ _).trans (mul_le_mul_of_nonneg_right (posJ_norm_le (by positivity) fun x hx => ?_)
      (norm_nonneg _))
    rw [abs_mul,abs_mul,pow_three]
    have a0 := (hφ t ht τ hτ (r 0)).2 x hx
    have a1 := (hφ t ht τ hτ (r 1)).2 x hx
    have a2 := (hφ t ht τ hτ (r 2)).2 x hx
    calc |phiW τ S c d t (r 0) x| * |phiW τ S c d t (r 1) x| * |phiW τ S c d t (r 2) x| ≤ G'*G'*G' := by
          gcongr
      _ = G'*(G'*G') := by ring
  exact ret2_symbol hS Z Y hY hY2 _ R2 R3 R (max R3 (max R (R2+1))) (le_max_left _ _)
    ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _)) hT
    (by have := faceC_pos (mul_pos two_pos hm); positivity) hC0 (by unfold rate3; positivity) hθ hp hb

end
end SlabHeat3D
