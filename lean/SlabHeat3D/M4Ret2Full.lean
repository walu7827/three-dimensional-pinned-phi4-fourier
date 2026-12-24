import SlabHeat3D.M4Ret2TranC
import SlabHeat3D.M4Ret2Leg

/-!
# M4, le:dir-return, second line: the tensor form with the one-leg kernel error substituted

`ret2_ten` with `D_t=B=(energyDrift U)^T`, `U_r=U` (`oneLeg_flowMat`), and the one-leg bound `E_h` of
`ret2_leg`, for a weight `S` close to the frozen form `∑_rφ_rP_r` (`ret2_full`).
-/

namespace SlabHeat3D
open Finset Matrix EulerSum Tensor FejerHolder FiniteMin
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 4000000 in
/-- **le:dir-return, second line, on the tensor, with the one-leg kernel error.** -/
theorem ret2_full {ν : ℝ} (p : 0<ν) {σ Qs cs : ℝ} (hσ : 0 ≤ σ) (hQs : 0 ≤ Qs) (hcs : 0<cs)
    {ι : Type} [Fintype ι] [DecidableEq ι] (φ : ι → ℝ → ℝ)
    (g : ι → Bool → SlabWave → ℝ) {L G Gw Lg : ℝ} (hL : 0 ≤ L) (hG : 0 ≤ G)
    (hφ : ∀ r,∀ x ∈ Set.Icc (0:ℝ) 1,∀ y ∈ Set.Icc (0:ℝ) 1,|φ r x-φ r y| ≤ L*|x-y|)
    (hφb : ∀ r,∀ x ∈ Set.Icc (0:ℝ) 1,|φ r x| ≤ G)
    (w : ∀ r : Fin 3 → ι,WtOK ν (fun l => g (r l)) Gw) (hLg : 0 ≤ Lg)
    (hLh : ∀ r b x y,|g r b x-g r b y| ≤ Lg*(ch3 x y)^(1/4:ℝ)) (hg : ∀ r s k,g r (!s) (-k)=g r s k) :
    ∃ D K c Q t0 La : ℝ,0 ≤ D ∧ 0 ≤ K ∧ 0<c ∧ 0 ≤ Q ∧ 0<t0 ∧ 0 ≤ La ∧
    ∀ {T : ℝ},0 ≤ T → ∀ {ζ : ℝ},0<ζ → ∃ R N : ℕ,∃ C : ℝ,0 ≤ C ∧
      ∀ n ≥ N,∀ M (_ : NeZero M) {Nr : ℕ},2*Nr<n+1 → 2*Nr<M → 0<n →
      ∀ (P : ι → Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)
        {Sw : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ},Sw.PosSemidef → ∀ {G2 σ₁ : ℝ},
      0 ≤ G2 → 0 ≤ σ₁ →
      (∀ r,‖posJ (n:=n) (M:=M) (φ r)‖ ≤ G2) → (∀ r,‖posMul (n:=n) (M:=M) (φ r)‖ ≤ G2) →
      (∀ r,‖P r‖ ≤ σ) → (∀ r,‖polMat (sampleC (n:=n) (M:=M) (fun b => rcw (g r b)))‖ ≤ σ) →
      (∀ r (k : ℕ),‖(P r-polMat (sampleC (n:=n) (M:=M) (fun b => rcw (g r b))))*farP k‖ ≤ Qs*Real.exp (-cs*k)) →
      (∀ r (k' k : ℕ),k' ≤ k → ‖((1:Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)-farP k')*P r*farP k‖ ≤
        Qs*Real.exp (-cs*((k:ℝ)-k'))) →
      ‖Sw‖ ≤ σ₁ → ‖∑ r,posJ (φ r)*P r‖ ≤ σ₁ →
      ∀ {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<ν^4) (R2 i : ℕ) (Z : Ten (SlabCoord (Site n M)) (2*i+4)),
      let U := hartreeEnergyRoot n M p zero_le_one hε hs
      ∃ Y : Fin (2*i+4) → Ten (SlabCoord (Site n M)) (2*i+4),
        (∀ h W,wLeg Sw h W Z=inner ℝ (Y h) (legOp W h (Y h))) ∧ (∀ h,‖Y h‖^2=wLeg Sw h 1 Z) ∧
        |inner ℝ ((∫ t in (0)..T,retG Sw (energyDriftMatrix U)ᵀ U i t) Z) Z-
          6*∑ h,(∑ r : Fin 3 → ι,inner ℝ (legOp (quantSymC (n:=n) (M:=M)
            (fun _ : Unit => fun x => φ (r 0) x*φ (r 1) x*φ (r 2) x)
              (fun _ s k => jLim ν (fun l => g (r l)) s k)) h (Y h)) (Y h)+
            inner ℝ (Y h) (legOp (∑ r : Fin 3 → ι,posJ (fun x => φ (r 0) x*φ (r 1) x*φ (r 2) x)*
              (perGen ν n M*HmC ν (c3 ν (fun l b => rcw (g (r l) b)) T)-
                HmC ν (c3 ν (fun l b => rcw (g (r l) b)) T)*perGen ν n M)) h (Y h)))| ≤
        6*∑ h,(‖Y h‖*(T*(3*((1/ν)^2*σ₁)^2*((1/ν)^2*‖Sw-∑ r,posJ (φ r)*P r‖)+
          (Fintype.card ι*((L/n)*La*(2/t0)*(2*(1+1/(t0/2)))^3*σ*(1/ν)))*(3*(Fintype.card ι*G2*((1/ν)^2*σ))^2))*‖Y h‖+
        (Fintype.card ι:ℝ)^3*G2^3*(T*((epsW ν σ*rootShiftC ν ε*(1+T)+Q*Real.exp (T*K)*(1+T)*Real.exp (-c*R2))*‖Y h‖+
          2*((1/ν)^2*σ)^3*∑ l ∈ nearSet (n:=n) R2,‖legOp (layerP (M:=M) l) h (Y h)‖)))+
          ∑ r : Fin 3 → ι,(1/2)*(T*rate3 ν Gw Lg T Nr)*
            (‖legOp (posJ (fun x => φ (r 0) x*φ (r 1) x*φ (r 2) x)) h (Y h)‖*‖Y h‖)+
          (ζ*‖Y h‖^2+C*inner ℝ (legOp (faceBand R) h (Y h)) (Y h))+D*(1+T)^(-(1:ℝ)/6)*‖Y h‖^2) := by
  obtain ⟨D,hD0,hD⟩ := ret2_ten p φ g hL hG hφ hφb w hLg hLh hg
  obtain ⟨K,c,Q,t0,La,hK,hc,hQ,ht0,hLa,hlg⟩ := ret2_leg p hσ hQs hcs
  refine ⟨D,K,c,Q,t0,La,hD0,hK,hc,hQ,ht0,hLa,fun {T} hT {ζ} hζ => ?_⟩
  obtain ⟨R,N,C,hC0,hR⟩ := hD hT hζ
  refine ⟨R,N,C,hC0,fun n hn M _ Nr h1 h2 hn0 P Sw hS G2 σ₁ hG2 hσ₁ hPJ hPM hP hP' hPf hPc hSn hS₁ ε hε hs R2 i Z => ?_⟩
  intro U
  have hE := fun (h : Fin (2*i+4)) (Y : Ten (SlabCoord (Site n M)) (2*i+4)) =>
    hlg n M hn0 φ P (fun r b => rcw (g r b)) Sw hL hG2 hσ₁ hφ hPJ hPM hP hP' hPf hPc hSn hS₁ hε hs hT R2 h Y
  exact hR n hn M ‹_› h1 h2 hS (energyDriftMatrix U)ᵀ U i Z _ (fun h Y => by
    have := hE h Y
    simp only [oneLeg_flowMat] at this
    exact this)

end
end SlabHeat3D
