import SlabHeat3D.M4DirLevelRetC
import SlabHeat3D.M4DirChoice

/-!
# M4, le:dir-return second line: the parameters of one level

pr:dir-energy needs `ζ` "much smaller than `ξ_0`". Given `τ` and `ϑ`, the choices `T` (tail
`D(1+T)^{-1/6}`), `ζ=θ=τϑ/8`, `η` (the face weight), `R_3`, `R_2` (cut depths), the cut-off `N_r`, then
`n` large and `ε` small make (for any `T` with `D(1+T)^{-1/6}\le τϑ/8`, the same `T` as the insertion `grP`) the symbol shift of `ret2_concreteSym` at most `12τϑ`, provided the
weight change satisfies `39m_0(a^2σ_b)^2\le τϑ` (which `δ_b` small gives) and the frozen comparison is
`\le τK'(1/n+ε)` (`S00_frozen`). The band coefficient `C_b` and depth `R_b` are fixed before `n`
(`ret2_small`).
-/

namespace SlabHeat3D
open Finset Matrix EulerSum Tensor FejerHolder FiniteMin
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 8000000 in
/-- **The second line of one level with its parameters chosen.** -/
theorem ret2_small {ν : ℝ} (p : 0<ν) {ι : Type} [DecidableEq ι] (S : Finset ι) (TE TO : ι → C(SlabWave,ℝ))
    (hT : ∀ i ∈ S,TE i ∈ trigAlg ∧ TO i ∈ trigAlg ∧ (∀ k,TE i (-k)=TE i k) ∧ ∀ k,TO i (-k)=-TO i k)
    {T1 : ℝ} (T0 : ℝ) {c d : ι → ℝ × ℝ → ℝ} (hc : ∀ i,PieceSmooth T1 (c i) ∧ PieceSmooth T1 (d i))
    (R0 : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    ∃ D : ℝ,0 ≤ D ∧
    ∀ {K' σb Kc : ℝ},0 ≤ K' → 0 ≤ σb → 0 ≤ Kc → ∀ (Nb : ℕ) {τ : ℝ},0<τ → τ ≤ 1 → ∀ {ϑ : ℝ},0<ϑ →
    ∀ {T : ℝ},0 ≤ T → D*(1+T)^(-(1:ℝ)/6) ≤ τ*ϑ/8 → ∃ Rb N Nr0 : ℕ,∃ Cb ε1 : ℝ,0 ≤ Cb ∧ 0<ε1 ∧
      ∀ n ≥ N,∀ M (_ : NeZero M) {Nr : ℕ},Nr0 ≤ Nr → 2*Nr<n+1 → 2*Nr<M →
      ∀ {fE fO : ι → ℤ → Face M → ℝ},(∀ i,PtSum A R0 (fE i) ∧ PtSum A R0 (fO i)) →
      (∀ i ∈ S,KLoc R0 A (fE i) ∧ KLoc R0 A (fO i)) →
      (∀ i ∈ S,∀ k : SlabGrid n M,perHat (wrapP (fE i)) k=TE i (gwv k)) →
      (∀ i ∈ S,∀ k : SlabGrid n M,perHat (wrapP (fO i)) k=-Complex.I*TO i (gwv k)) →
      ∀ t ∈ Set.Icc 0 T0,
      ∀ {Sw : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ},Sw.PosSemidef →
      ∀ (S0 : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) {σ₁ : ℝ},0 ≤ σ₁ → σ₁ ≤ σb →
      ‖Sw‖ ≤ σ₁ → ‖S0‖ ≤ σ₁ → ‖∑ r,posJ (phiW τ S c d t r)*PW (freeRoot n M p) S fE fO r‖ ≤ σ₁ →
      ∀ (S00 : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) {m0 : ℝ},0 ≤ m0 →
      39*m0*((1/ν)^2*σb)^2 ≤ τ*ϑ → ‖S00‖ ≤ σ₁ →
      ∀ {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<ν^4),ε ≤ ε1 →
      ‖S00-∑ r,posJ (phiW τ S c d t r)*PW (freeRoot n M p) S fE fO r‖ ≤ τ*(K'*(1/n+ε)) →
      (∀ t,0 ≤ t → t ≤ T → ∀ x y,|lineM (hartreeEnergyRoot n M p zero_le_one hε hs)⁻¹ ((S0-S00)*
        oneLegMat (hartreeEnergyRoot n M p zero_le_one hε hs) t) x y| ≤ m0*markDecay t) → ∀ (cb : ℕ → ℝ),(∀ l,|cb l| ≤ Kc) →
      Sw-S0=∑ l ∈ range Nb,cb l • faceHM (energyDriftMatrix (hartreeEnergyRoot n M p zero_le_one hε hs))ᵀ l →
      ∀ (i : ℕ) (Z : Ten (SlabCoord (Site n M)) (2*i+4)),
      let U := hartreeEnergyRoot n M p zero_le_one hε hs
      ∃ Y : Fin (2*i+4) → Ten (SlabCoord (Site n M)) (2*i+4),
        (∀ h W,wLeg Sw h W Z=inner ℝ (Y h) (legOp W h (Y h))) ∧ (∀ h,‖Y h‖^2=wLeg Sw h 1 Z) ∧
        |inner ℝ ((∫ t in (0)..T,retG Sw (energyDriftMatrix U)ᵀ U i t) Z) Z-
          6*∑ h,(∑ r : Fin 3 → Option ({i // i ∈ S} × Bool),inner ℝ (legOp (quantSymC (n:=n) (M:=M)
            (fun _ : Unit => fun x => phiW τ S c d t (r 0) x*phiW τ S c d t (r 1) x*phiW τ S c d t (r 2) x)
              (fun _ s k => jLim ν (fun l => gW ν S (fun i => TE i) (fun i => TO i) (r l)) s k)) h (Y h)) (Y h)+
            inner ℝ (Y h) (legOp (∑ r : Fin 3 → Option ({i // i ∈ S} × Bool),posJ (fun x => phiW τ S c d t (r 0) x*phiW τ S c d t (r 1) x*phiW τ S c d t (r 2) x)*
              (perGen ν n M*HmC ν (c3 ν (fun l b => rcw (gW ν S (fun i => TE i) (fun i => TO i) (r l) b)) T)-
                HmC ν (c3 ν (fun l b => rcw (gW ν S (fun i => TE i) (fun i => TO i) (r l) b)) T)*perGen ν n M)) h (Y h)))| ≤
        ∑ h,wLeg Sw h ((12*(τ*ϑ)) • (1 : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)+Cb • faceBand (n:=n) (M:=M) Rb) Z := by
  classical
  obtain ⟨Gw,Lg,D,K,c0,Q,t0,La,mr,Cx,κ,β0,hGw,hLg,hD0,hK,hc0,hQ,ht0,hLa,hm,hCx,hκ,hβ0,L,G,σ,Pφ,hL,hG,hσ,hPφ,hR⟩ :=
    ret2_concreteSym p S TE TO hT T0 hc R0 hA
  refine ⟨D,hD0,?_⟩
  intro K' σb Kc hK' hσb hKc Nb τ hτ hτ1 ϑ hϑ T hT0 hTD
  have hx : 0<τ*ϑ/8 := by positivity
  obtain ⟨R,N,C,hC,hRN⟩ := hR hT0 hx
  have ha2' : 0 ≤ (1/ν)^2*σb := by positivity
  have hfc : 0 < faceC (2*mr) := faceC_pos (by linarith)
  have hcW0 : 0 ≤ 2*Nb*((β0+1)^Nb*(1/ν))^2 := by positivity
  have hCf0 : 0 ≤ 2*Nb*(Kc/2)^2*(2*(2*(Cx*(κ+1)^Nb))^2*faceC (2*mr)) := by positivity
  have hkA0 : 0 ≤ T*(3*((1/ν)^2*σb)^2/2) := by positivity
  obtain ⟨η,hηd⟩ : ∃ η : ℝ,η=τ*ϑ/8/(2*(T*(3*((1/ν)^2*σb)^2/2)*(2*Nb*((β0+1)^Nb*(1/ν))^2)+1)) := ⟨_,rfl⟩
  have hη : 0<η := by rw [hηd]; positivity
  have hηc : T*(3*((1/ν)^2*σb)^2/2)*(η*(2*Nb*((β0+1)^Nb*(1/ν))^2)) ≤ τ*ϑ/8/2 := by
    rw [hηd]
    set u := T*(3*((1/ν)^2*σb)^2/2)*(2*Nb*((β0+1)^Nb*(1/ν))^2)
    have hu : 0 ≤ u := by positivity
    have e : T*(3*((1/ν)^2*σb)^2/2)*(τ*ϑ/8/(2*(u+1))*(2*Nb*((β0+1)^Nb*(1/ν))^2))=τ*ϑ/8*(u/(2*(u+1))) := by
      simp only [u]; field_simp
    rw [e]
    have : u/(2*(u+1)) ≤ 1/2 := by rw [div_le_iff₀ (by positivity)]; linarith
    calc τ*ϑ/8*(u/(2*(u+1))) ≤ τ*ϑ/8*(1/2) := mul_le_mul_of_nonneg_left this hx.le
      _ = τ*ϑ/8/2 := by ring
  obtain ⟨R3,hR3⟩ := choose_R (A:=T*(3*((1/ν)^2*σb)^2/2)*(2*Nb*(Kc/2)^2*(2*(2*(Cx*(κ+1)^Nb))^2*faceC (2*mr))/η))
    (c:=2*mr) (by linarith) (by positivity : 0<τ*ϑ/8/2)
  have hK30 : 0 ≤ (Fintype.card (Option ({i // i ∈ S} × Bool)):ℝ)^3*G^3 := by positivity
  obtain ⟨R2,hR2⟩ := choose_R (A:=(Fintype.card (Option ({i // i ∈ S} × Bool)):ℝ)^3*G^3*T*(Q*Real.exp (T*K)*(1+T))) (c:=c0) hc0
    (by positivity : 0<τ*ϑ/8/2)
  have hrate : ∀ Nr : ℕ,rate3 ν Gw Lg T Nr=(1/6)*(2*(3*(Gw*(6*(T/ν^2+2/ν^3)/ν)+Lg*(1/ν^2)))*
      (4*(3*(Gw*(1/ν^2)))^2))*(12/((Nr:ℝ)+1))^(1/4:ℝ) := fun Nr => by
    unfold rate3; rw [abs_of_nonneg hT0]; ring
  obtain ⟨Nr0,hNr0⟩ := choose_N (A:=(Fintype.card (Fin 3 → Option ({i // i ∈ S} × Bool)):ℝ)*((1/2)*(T*((1/6)*(2*(3*(Gw*(6*(T/ν^2+2/ν^3)/ν)+
    Lg*(1/ν^2)))*(4*(3*(Gw*(1/ν^2)))^2))))*Pφ)) hx
  obtain ⟨cX,hcX⟩ : ∃ y : ℝ,y=T*(3*((1/ν)^2*σb)^2*((1/ν)^2*(τ*K'))) := ⟨_,rfl⟩
  have hcX0 : 0 ≤ cX := by rw [hcX]; positivity
  obtain ⟨cB,hcB⟩ : ∃ y : ℝ,y=T*((Fintype.card (Option ({i // i ∈ S} × Bool))*(L*La*(2/t0)*(2*(1+1/(t0/2)))^3*σ*(1/ν)))*
      (3*(Fintype.card (Option ({i // i ∈ S} × Bool))*G*((1/ν)^2*σ))^2)) := ⟨_,rfl⟩
  have hcB0 : 0 ≤ cB := by rw [hcB]; positivity
  obtain ⟨Nn,hNn⟩ := choose_n (a:=cX+cB) (by positivity) (by positivity : 0<τ*ϑ/8/2)
  have hew : 0 ≤ epsW ν σ := by unfold epsW; positivity
  obtain ⟨cE,hcE⟩ : ∃ y : ℝ,y=cX+(Fintype.card (Option ({i // i ∈ S} × Bool)):ℝ)^3*G^3*T*(epsW ν σ*(3*(1/ν^2)/(2*ν))*(1+T)) := ⟨_,rfl⟩
  have hcE0 : 0 ≤ cE := by rw [hcE]; positivity
  refine ⟨max R3 (max R (R2+1)),max N (max Nn 1),Nr0,
    6*(T*(3*((1/ν)^2*σb)^2/2*(2*Nb*(Kc/2)^2*(2*(2*(Cx*(κ+1)^Nb))^2*faceC (2*mr))/η))+C+
      ((Fintype.card (Option ({i // i ∈ S} × Bool)):ℝ)^3*G^3*T*(2*((1/ν)^2*σ)^3))^2*(2*R2+2)/(4*(τ*ϑ/8))),
    min 1 ((τ*ϑ/8/2)/(cE+1)),by positivity,by positivity,?_⟩
  intro n hn M _ Nr hNr h1 h2 fE fO hP hKl pE pO t ht Sw hS S0 σ₁ hσ₁ hσb1 hSn hS0 hS₁ S00 m0 hm0 hm0b hS00
    ε hε hs hε1 hSD hDe cb hcb hSe i Z U
  have hnN : N ≤ n := le_of_max_le_left hn
  have hnn : Nn ≤ n := le_of_max_le_left (le_of_max_le_right hn)
  have hn1 : 1 ≤ n := le_of_max_le_right (le_of_max_le_right hn)
  have hRN' := hRN n hnN M ‹_› h1 h2 (by omega) hP hKl pE pO t ht τ ⟨hτ.le,hτ1⟩ hS S0 hσ₁ hSn hS0 hS₁ S00 hm0 hS00 hε hs
    hDe Nb cb hη hcb hSe R2 R3 i hx Z
  obtain ⟨Y,hY,hY2,hb⟩ := hRN'
  refine ⟨Y,hY,hY2,hb.trans (sum_le_sum fun h _ => wLeg_coef_mono hS ?_ ?_ _ h Z)⟩
  · have q1 : (1/ν)^2*σ₁ ≤ (1/ν)^2*σb := mul_le_mul_of_nonneg_left hσb1 (by positivity)
    have q2 : ((1/ν)^2*σ₁)^2 ≤ ((1/ν)^2*σb)^2 := pow_le_pow_left₀ (by positivity) q1 2
    have hnp : (0:ℝ) < n := by exact_mod_cast hn1
    have hS0n : 0 ≤ ‖S00-∑ r,posJ (phiW τ S c d t r)*PW (freeRoot n M p) S fE fO r‖ := norm_nonneg _
    -- the first term
    have t1 : T*((3*((1/ν)^2*σ₁)^2*((1/ν)^2*‖S00-∑ r,posJ (phiW τ S c d t r)*PW (freeRoot n M p) S fE fO r‖))+
        ((Fintype.card (Option ({i // i ∈ S} × Bool))*((L/n)*La*(2/t0)*(2*(1+1/(t0/2)))^3*σ*(1/ν)))*
          (3*(Fintype.card (Option ({i // i ∈ S} × Bool))*G*((1/ν)^2*σ))^2))) ≤ (cX+cB)/n+cX*ε := by
      have a1 : 3*((1/ν)^2*σ₁)^2*((1/ν)^2*‖S00-∑ r,posJ (phiW τ S c d t r)*PW (freeRoot n M p) S fE fO r‖) ≤
          3*((1/ν)^2*σb)^2*((1/ν)^2*(τ*(K'*(1/n+ε)))) := by
        have := mul_le_mul_of_nonneg_left hSD (by positivity : (0:ℝ) ≤ (1/ν)^2)
        exact mul_le_mul (by linarith) this (by positivity) (by positivity)
      have e1 : T*(3*((1/ν)^2*σb)^2*((1/ν)^2*(τ*(K'*(1/n+ε)))))=cX/n+cX*ε := by rw [hcX]; field_simp
      have e2 : T*((Fintype.card (Option ({i // i ∈ S} × Bool))*((L/n)*La*(2/t0)*(2*(1+1/(t0/2)))^3*σ*(1/ν)))*
          (3*(Fintype.card (Option ({i // i ∈ S} × Bool))*G*((1/ν)^2*σ))^2))=cB/n := by rw [hcB]; field_simp
      have := mul_le_mul_of_nonneg_left a1 hT0
      rw [mul_add,e2]
      have e3 : (cX+cB)/n=cX/n+cB/n := by ring
      linarith
    have hNn' := hNn n hnn
    -- the ε terms
    have hε1' : ε ≤ (τ*ϑ/8/2)/(cE+1) := hε1.trans (min_le_right _ _)
    have tε : cE*ε ≤ τ*ϑ/8/2 := by
      calc cE*ε ≤ cE*((τ*ϑ/8/2)/(cE+1)) := mul_le_mul_of_nonneg_left hε1' hcE0
        _ = (τ*ϑ/8/2)*(cE/(cE+1)) := by ring
        _ ≤ (τ*ϑ/8/2)*1 := mul_le_mul_of_nonneg_left (by rw [div_le_one (by positivity)]; linarith) (by positivity)
        _ = _ := mul_one _
    have t2 : (Fintype.card (Option ({i // i ∈ S} × Bool)):ℝ)^3*G^3*T*(epsW ν σ*rootShiftC ν ε*(1+T)+Q*Real.exp (T*K)*(1+T)*Real.exp (-c0*R2)) =
        (cE-cX)*ε+(Fintype.card (Option ({i // i ∈ S} × Bool)):ℝ)^3*G^3*T*(Q*Real.exp (T*K)*(1+T))*Real.exp (-c0*R2) := by
      rw [hcE]; unfold rootShiftC; ring
    have hR2' := hR2 R2 le_rfl
    -- the weight change
    have tE : 39*m0*((1/ν)^2*σ₁)^2 ≤ τ*ϑ := (mul_le_mul_of_nonneg_left q2 (by positivity)).trans hm0b
    -- the face errors
    have hR3' := hR3 R3 le_rfl
    have t4 : T*(3*((1/ν)^2*σ₁)^2/2*(η*(2*Nb*((β0+1)^Nb*(1/ν))^2)+
        2*Nb*(Kc/2)^2*(2*(2*(Cx*(κ+1)^Nb))^2*faceC (2*mr))*Real.exp (-(2*mr)*R3)/η)) ≤ τ*ϑ/8/2+τ*ϑ/8/2 := by
      have b1 : T*(3*((1/ν)^2*σ₁)^2/2) ≤ T*(3*((1/ν)^2*σb)^2/2) := by gcongr
      have e : T*(3*((1/ν)^2*σ₁)^2/2*(η*(2*Nb*((β0+1)^Nb*(1/ν))^2)+
          2*Nb*(Kc/2)^2*(2*(2*(Cx*(κ+1)^Nb))^2*faceC (2*mr))*Real.exp (-(2*mr)*R3)/η))=
          T*(3*((1/ν)^2*σ₁)^2/2)*(η*(2*Nb*((β0+1)^Nb*(1/ν))^2))+
          T*(3*((1/ν)^2*σ₁)^2/2)*(2*Nb*(Kc/2)^2*(2*(2*(Cx*(κ+1)^Nb))^2*faceC (2*mr))/η)*Real.exp (-(2*mr)*R3) := by ring
      rw [e]
      have c1 := mul_le_mul_of_nonneg_right b1 (by positivity : 0 ≤ η*(2*Nb*((β0+1)^Nb*(1/ν))^2))
      have c2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right b1
        (by positivity : 0 ≤ 2*Nb*(Kc/2)^2*(2*(2*(Cx*(κ+1)^Nb))^2*faceC (2*mr))/η)) (Real.exp_pos (-(2*mr)*R3)).le
      linarith
    -- the cut-off
    have t5 : (Fintype.card (Fin 3 → Option ({i // i ∈ S} × Bool)):ℝ)*((1/2)*(T*rate3 ν Gw Lg T Nr)*Pφ) ≤ τ*ϑ/8 := by
      rw [hrate]
      have := hNr0 Nr hNr
      calc _ = (Fintype.card (Fin 3 → Option ({i // i ∈ S} × Bool)):ℝ)*((1/2)*(T*((1/6)*(2*(3*(Gw*(6*(T/ν^2+2/ν^3)/ν)+
            Lg*(1/ν^2)))*(4*(3*(Gw*(1/ν^2)))^2))))*Pφ)*(12/((Nr:ℝ)+1))^(1/4:ℝ) := by ring
        _ ≤ _ := this
    have hε0 : 0 ≤ cX*ε := by positivity
    have e8 : (cE-cX)*ε+cX*ε=cE*ε := by ring
    nlinarith
  · have q1 : (1/ν)^2*σ₁ ≤ (1/ν)^2*σb := mul_le_mul_of_nonneg_left hσb1 (by positivity)
    have q2 : ((1/ν)^2*σ₁)^2 ≤ ((1/ν)^2*σb)^2 := pow_le_pow_left₀ (by positivity) q1 2
    have : T*(3*((1/ν)^2*σ₁)^2/2*(2*Nb*(Kc/2)^2*(2*(2*(Cx*(κ+1)^Nb))^2*faceC (2*mr))/η)) ≤
        T*(3*((1/ν)^2*σb)^2/2*(2*Nb*(Kc/2)^2*(2*(2*(Cx*(κ+1)^Nb))^2*faceC (2*mr))/η)) := by gcongr
    linarith

end
end SlabHeat3D
