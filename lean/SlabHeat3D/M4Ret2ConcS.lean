import SlabHeat3D.M4Ret2Conc
import SlabHeat3D.M4Ret2FaceS

/-!
# M4, le:dir-return second line for the concrete weight, without the boundary weight change in `T`

`ret2_concrete` through `ret2_fullS`: the frozen weight `S_0` (which contains `τδ_bΩ^{2h_b}`) is replaced in
the `T`-term by `S_{00}`, and the change costs `39m_0(a^2σ_1)^2` (`ret2_concreteS`).
-/

namespace SlabHeat3D
open Finset Matrix EulerSum Tensor FejerHolder FiniteMin
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 4000000 in
/-- **`ret2_concrete` with the boundary weight change paid by its maximal entry** (`ret2_fullS`). -/
theorem ret2_concreteS {ν : ℝ} (p : 0<ν) {ι : Type} [DecidableEq ι] (S : Finset ι) (TE TO : ι → C(SlabWave,ℝ))
    (hT : ∀ i ∈ S,TE i ∈ trigAlg ∧ TO i ∈ trigAlg ∧ (∀ k,TE i (-k)=TE i k) ∧ ∀ k,TO i (-k)=-TO i k)
    {T1 : ℝ} (T0 : ℝ) {c d : ι → ℝ × ℝ → ℝ} (hc : ∀ i,PieceSmooth T1 (c i) ∧ PieceSmooth T1 (d i))
    (R0 : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    ∃ Gw Lg D K c0 Q t0 La mr Cx κ β0 : ℝ,0 ≤ Gw ∧ 0 ≤ Lg ∧ 0 ≤ D ∧ 0 ≤ K ∧ 0<c0 ∧ 0 ≤ Q ∧ 0<t0 ∧ 0 ≤ La ∧
    0 < mr ∧ 0 ≤ Cx ∧ 0 ≤ κ ∧ 0 ≤ β0 ∧ ∃ L G σ : ℝ,0 ≤ L ∧ 0 ≤ G ∧ 0 ≤ σ ∧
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
      ∀ (R2 R3 i : ℕ) (Z : Ten (SlabCoord (Site n M)) (2*i+4)),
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
        6*∑ h,(‖Y h‖*(T*(3*((1/ν)^2*σ₁)^2*((1/ν)^2*‖S00-∑ r,posJ (phiW τ S c d t r)*PW (freeRoot n M p) S fE fO r‖)+
          (Fintype.card (Option ({i // i ∈ S} × Bool))*((L/n)*La*(2/t0)*(2*(1+1/(t0/2)))^3*σ*(1/ν)))*(3*(Fintype.card (Option ({i // i ∈ S} × Bool))*G*((1/ν)^2*σ))^2))*‖Y h‖+
        (Fintype.card (Option ({i // i ∈ S} × Bool)):ℝ)^3*G^3*(T*((epsW ν σ*rootShiftC ν ε*(1+T)+Q*Real.exp (T*K)*(1+T)*Real.exp (-c0*R2))*‖Y h‖+
          2*((1/ν)^2*σ)^3*∑ l ∈ nearSet (n:=n) R2,‖legOp (layerP (M:=M) l) h (Y h)‖))+
          39*m0*((1/ν)^2*σ₁)^2*‖Y h‖)+
          (T*(3*((1/ν)^2*σ₁)^2/2*(η*cW+Cf*Real.exp (-(2*mr)*R3)/η))*‖Y h‖^2+
            T*(3*((1/ν)^2*σ₁)^2/2*(Cf/η))*inner ℝ (legOp (faceBand R3) h (Y h)) (Y h))+
          ∑ r : Fin 3 → Option ({i // i ∈ S} × Bool),(1/2)*(T*rate3 ν Gw Lg T Nr)*
            (‖legOp (posJ (fun x => phiW τ S c d t (r 0) x*phiW τ S c d t (r 1) x*phiW τ S c d t (r 2) x)) h (Y h)‖*‖Y h‖)+
          (ζ*‖Y h‖^2+C*inner ℝ (legOp (faceBand R) h (Y h)) (Y h))+D*(1+T)^(-(1:ℝ)/6)*‖Y h‖^2)   := by
  classical
  obtain ⟨Gw,Lg,hGw,hLg,w,hLh,hg⟩ := gW_ok p S TE TO hT
  obtain ⟨L,G,hL,hG,hφ⟩ := phiW_ok S T0 hc
  obtain ⟨Qs,cs,hQs,hcs,hfc⟩ := PW_far_cut (ι:=ι) p R0 hA
  set u := ν^2+3*0*(1/ν^2)+12+1
  have hu : 0 ≤ u := by positivity
  set σ := (1+(2*(u*u*A)+2*(u*A)))+Gw
  have hσ : 0 ≤ σ := by positivity
  obtain ⟨D,K,c',Q,t0,La,mr,Cx,κ,β0,hD0,hK,hc',hQ,ht0,hLa,hm,hCx,hκ,hβ0,hR⟩ :=
    ret2_fullS p hσ hQs hcs (gW ν S (fun i => TE i) (fun i => TO i)) hL hG w hLg hLh hg
  refine ⟨Gw,Lg,D,K,c',Q,t0,La,mr,Cx,κ,β0,hGw,hLg,hD0,hK,hc',hQ,ht0,hLa,hm,hCx,hκ,hβ0,L,G,σ,hL,hG,hσ,
    fun {T} hT {ζ} hζ => ?_⟩
  obtain ⟨R,N,C,hC0,hRN⟩ := hR hT hζ
  refine ⟨R,max N (2*R0),C,hC0,fun n hn M _ Nr h1 h2 hn0 fE fO hP hK pE pO t ht τ hτ Sw hS S0 σ₁ hσ₁
    hSn hS0 hS₁ S00 m0 hm0 hS00 ε hε hs hDe Nb cb Kc η hη hcb hSe R2 R3 i Z => ?_⟩
  have hR0 : 2*R0<n+1 := by have := le_of_max_le_right hn; omega
  have hF : ‖freeRoot n M p‖ ≤ u := root_norm_le (n:=n) (M:=M) p le_rfl le_rfl (zero_stiff p) le_rfl
  obtain ⟨far,cut⟩ := hfc n M hR0 S fE fO (fun i => TE i) (fun i => TO i) hK pE pO
  exact hRN (phiW τ S c d t) (fun r => (hφ t ht τ hτ r).1) (fun r => (hφ t ht τ hτ r).2) n
    (le_of_max_le_left hn) M ‹_› h1 h2 hn0 (PW (freeRoot n M p) S fE fO) hS S0 hG hσ₁
    (fun r => posJ_norm_le hG (hφ t ht τ hτ r).2) (fun r => posMul_norm_le hG (hφ t ht τ hτ r).2)
    (fun r => (PW_norm_le S hF hA hP r).trans (le_add_of_nonneg_right hGw))
    (fun r => (polMat_norm_le (fun β => (rcw_bound ((w (fun _ => r)).bound 0 β.2) (gwv β.1))) hGw).trans
      (le_add_of_nonneg_left (by positivity)))
    far (fun r k' k _ => cut r k' k ‹_›) hSn hS0 hS₁ S00 hm0 hS00 hε hs hDe Nb cb hη hcb hSe R2 R3 i Z

/-- **The hypothesis on the weight change for `S_0-S_{00}=c(B^h)^TB^h`** (`hb_line_entry`), with
`m_0=|c|(κ_K+3)^{2h}C_{\rm mix}`. -/
theorem hDe_boundary {n M : ℕ} [NeZero M] {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4) {C T : ℝ} (hc : 0<C)
    (decay : ∀ u ∈ Set.Icc (0:ℝ) T,positionMaximum (hartreeEnergyRoot n M hν zero_le_one hε hs)
      (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    {κK : ℝ} (hκ : 0 ≤ κK)
    (hK : ∀ u,∑ l,|(hartreeEnergyRoot n M hν zero_le_one hε hs*hartreeEnergyRoot n M hν zero_le_one hε hs) l u| ≤ κK)
    (c : ℝ) (h : ℕ) {S0 S00 : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ}
    (he : S0-S00=c • ((((energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ)^h)ᵀ*
      ((energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ)^h)) :
    ∀ t,0 ≤ t → t ≤ T → ∀ x y,|lineM (hartreeEnergyRoot n M hν zero_le_one hε hs)⁻¹ ((S0-S00)*
        oneLegMat (hartreeEnergyRoot n M hν zero_le_one hε hs) t) x y| ≤
      (|c| * ((κK+3)^(2*h)*mixedCost44 ν C))*markDecay t := by
  intro t ht htT x y
  rw [he]
  refine (hb_line_entry hν hε hs hc ht (fun u hu => decay u ⟨hu.1,hu.2.trans htT⟩) hκ hK c h x y).trans_eq ?_
  ring

end
end SlabHeat3D
