import SlabHeat3D.M4Ret2FaceT
import SlabHeat3D.M4Ret2Schur

/-!
# M4, le:dir-return second line: the frozen comparison without the boundary weight change

`ret2_fullF` charges `T‖S_0-∑_rφ_rP_r‖`, and `S_0` contains `τδ_bΩ^{2h_b}`, whose norm is not small: the
comparison would need `T` after `δ_b`, while `δ_b` is chosen after `τ`, and `T` after `τ`. directional.tex
(proof of le:dir-return) keeps the integrable maximal entry instead. Here `S_0` is compared with `S_{00}`
(the frozen weight without `τδ_bΩ^{2h_b}`) by `ret_weight_split`: the change costs
`39m_0(a^2σ_1)^2`, with no factor `T` (`ret2_fullS`).
-/

namespace SlabHeat3D
open Finset Matrix EulerSum Tensor FejerHolder FiniteMin
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 4000000 in
/-- **`ret2_fullF` with the weight change paid by its maximal entry**: `S_0` is compared with a second
frozen weight `S_{00}` through `ret_weight_split`; only `‖S_{00}-∑φ_rP_r‖` carries the cut `T`. -/
theorem ret2_fullS {ν : ℝ} (p : 0<ν) {σ Qs cs : ℝ} (hσ : 0 ≤ σ) (hQs : 0 ≤ Qs) (hcs : 0<cs)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (g : ι → Bool → SlabWave → ℝ) {L G Gw Lg : ℝ} (hL : 0 ≤ L) (hG : 0 ≤ G)
    (w : ∀ r : Fin 3 → ι,WtOK ν (fun l => g (r l)) Gw) (hLg : 0 ≤ Lg)
    (hLh : ∀ r b x y,|g r b x-g r b y| ≤ Lg*(ch3 x y)^(1/4:ℝ)) (hg : ∀ r s k,g r (!s) (-k)=g r s k) :
    ∃ D K c Q t0 La mr Cx κ β0 : ℝ,0 ≤ D ∧ 0 ≤ K ∧ 0<c ∧ 0 ≤ Q ∧ 0<t0 ∧ 0 ≤ La ∧ 0 < mr ∧ 0 ≤ Cx ∧ 0 ≤ κ ∧ 0 ≤ β0 ∧
    ∀ {T : ℝ},0 ≤ T → ∀ {ζ : ℝ},0<ζ → ∃ R N : ℕ,∃ C : ℝ,0 ≤ C ∧
      ∀ (φ : ι → ℝ → ℝ),(∀ r,∀ x ∈ Set.Icc (0:ℝ) 1,∀ y ∈ Set.Icc (0:ℝ) 1,|φ r x-φ r y| ≤ L*|x-y|) →
      (∀ r,∀ x ∈ Set.Icc (0:ℝ) 1,|φ r x| ≤ G) →
      ∀ n ≥ N,∀ M (_ : NeZero M) {Nr : ℕ},2*Nr<n+1 → 2*Nr<M → 0<n →
      ∀ (P : ι → Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)
        {Sw : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ},Sw.PosSemidef →
      ∀ (S0 : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) {G2 σ₁ : ℝ},
      0 ≤ G2 → 0 ≤ σ₁ →
      (∀ r,‖posJ (n:=n) (M:=M) (φ r)‖ ≤ G2) → (∀ r,‖posMul (n:=n) (M:=M) (φ r)‖ ≤ G2) →
      (∀ r,‖P r‖ ≤ σ) → (∀ r,‖polMat (sampleC (n:=n) (M:=M) (fun b => rcw (g r b)))‖ ≤ σ) →
      (∀ r (k : ℕ),‖(P r-polMat (sampleC (n:=n) (M:=M) (fun b => rcw (g r b))))*farP k‖ ≤ Qs*Real.exp (-cs*k)) →
      (∀ r (k' k : ℕ),k' ≤ k → ‖((1:Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)-farP k')*P r*farP k‖ ≤
        Qs*Real.exp (-cs*((k:ℝ)-k'))) →
      ‖Sw‖ ≤ σ₁ → ‖S0‖ ≤ σ₁ → ‖∑ r,posJ (φ r)*P r‖ ≤ σ₁ →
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
          6*∑ h,(∑ r : Fin 3 → ι,inner ℝ (legOp (quantSymC (n:=n) (M:=M)
            (fun _ : Unit => fun x => φ (r 0) x*φ (r 1) x*φ (r 2) x)
              (fun _ s k => jLim ν (fun l => g (r l)) s k)) h (Y h)) (Y h)+
            inner ℝ (Y h) (legOp (∑ r : Fin 3 → ι,posJ (fun x => φ (r 0) x*φ (r 1) x*φ (r 2) x)*
              (perGen ν n M*HmC ν (c3 ν (fun l b => rcw (g (r l) b)) T)-
                HmC ν (c3 ν (fun l b => rcw (g (r l) b)) T)*perGen ν n M)) h (Y h)))| ≤
        6*∑ h,(‖Y h‖*(T*(3*((1/ν)^2*σ₁)^2*((1/ν)^2*‖S00-∑ r,posJ (φ r)*P r‖)+
          (Fintype.card ι*((L/n)*La*(2/t0)*(2*(1+1/(t0/2)))^3*σ*(1/ν)))*(3*(Fintype.card ι*G2*((1/ν)^2*σ))^2))*‖Y h‖+
        (Fintype.card ι:ℝ)^3*G2^3*(T*((epsW ν σ*rootShiftC ν ε*(1+T)+Q*Real.exp (T*K)*(1+T)*Real.exp (-c*R2))*‖Y h‖+
          2*((1/ν)^2*σ)^3*∑ l ∈ nearSet (n:=n) R2,‖legOp (layerP (M:=M) l) h (Y h)‖))+
          39*m0*((1/ν)^2*σ₁)^2*‖Y h‖)+
          (T*(3*((1/ν)^2*σ₁)^2/2*(η*cW+Cf*Real.exp (-(2*mr)*R3)/η))*‖Y h‖^2+
            T*(3*((1/ν)^2*σ₁)^2/2*(Cf/η))*inner ℝ (legOp (faceBand R3) h (Y h)) (Y h))+
          ∑ r : Fin 3 → ι,(1/2)*(T*rate3 ν Gw Lg T Nr)*
            (‖legOp (posJ (fun x => φ (r 0) x*φ (r 1) x*φ (r 2) x)) h (Y h)‖*‖Y h‖)+
          (ζ*‖Y h‖^2+C*inner ℝ (legOp (faceBand R) h (Y h)) (Y h))+D*(1+T)^(-(1:ℝ)/6)*‖Y h‖^2) := by
  obtain ⟨D,hD0,hD⟩ := ret2_tenF p g hL hG w hLg hLh hg
  obtain ⟨K,c,Q,t0,La,hK,hc,hQ,ht0,hLa,hlg⟩ := ret2_leg p hσ hQs hcs
  obtain ⟨mr,Cx,κ,β0,hm,hCx,hκ,hβ0,hkl⟩ := ker_hb_leg p
  refine ⟨D,K,c,Q,t0,La,mr,Cx,κ,β0,hD0,hK,hc,hQ,ht0,hLa,hm,hCx,hκ,hβ0,fun {T} hT {ζ} hζ => ?_⟩
  obtain ⟨R,N,C,hC0,hR⟩ := hD hT hζ
  refine ⟨R,N,C,hC0,fun φ hφ hφb n hn M _ Nr h1 h2 hn0 P Sw hS S0 G2 σ₁ hG2 hσ₁ hPJ hPM hP hP' hPf hPc hSn hS0 hS₁ S00 m0 hm0 hS00 ε hε hs hDe
    Nb cb Kc η hη hcb hSe R2 R3 i Z => ?_⟩
  intro U cW Cf
  have hE := fun (h : Fin (2*i+4)) (Y : Ten (SlabCoord (Site n M)) (2*i+4)) =>
    ret_weight_split (hroot_symm p zero_le_one hε hs) hσ₁ hm0 hT (hinv_norm p hε hs) hS0 hS00 hDe h Y
      (hlg n M hn0 φ P (fun r b => rcw (g r b)) S00 hL hG2 hσ₁ hφ hPJ hPM hP hP' hPf hPc hS00 hS₁ hε hs hT R2 h Y)
  have hF : ∀ (h : Fin (2*i+4)) (Y : Ten (SlabCoord (Site n M)) (2*i+4)),
      |inner ℝ Y (legOp ((∫ t in (0:ℝ)..T,kerM U⁻¹ (Sw*oneLegMat U t)*(oneLegMat U t)ᵀ)-
        ∫ t in (0:ℝ)..T,kerM U⁻¹ (S0*oneLegMat U t)*(oneLegMat U t)ᵀ) h Y)| ≤
      T*(3*((1/ν)^2*σ₁)^2/2*(η*cW+Cf*Real.exp (-(2*mr)*R3)/η))*‖Y‖^2+
        T*(3*((1/ν)^2*σ₁)^2/2*(Cf/η))*inner ℝ (legOp (faceBand R3) h Y) Y := fun h Y =>
    form_lift _ (fun v => (hkl n M hε hs Nb cb hη hσ₁ hcb hSe hSn hS0 hT R3 v).trans_eq (by ring)) h Y
  exact hR φ hφ hφb n hn M ‹_› h1 h2 hS S0 (energyDriftMatrix U)ᵀ U i Z _ _ (fun h Y => by
    have := hE h Y
    simp only [oneLeg_flowMat] at this
    exact this) (fun h Y => by
    have := hF h Y
    simp only [oneLeg_flowMat] at this
    exact this)

end
end SlabHeat3D
