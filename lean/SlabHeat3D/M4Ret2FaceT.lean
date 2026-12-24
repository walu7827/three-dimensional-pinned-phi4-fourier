import SlabHeat3D.M4Ret2FaceK
import SlabHeat3D.M4Ret2Full

/-!
# M4, le:dir-return second line: the readout with a face part of the weight

The weight is `S_w=S_0+E_f`, `S_0` close in norm to the frozen form and `E_f=-τC_nH_b` face-local
(`ker_hb`). The readout `ret2_sym` is applied to the `S_0` kernel; the change of the kernel by `E_f`
enters only as a form, integrated in time (`iint_form`) and lifted to the leg (`form_lift`)
(`ret2_symF`, `ret2_tenF`).
-/

namespace SlabHeat3D
open Finset Matrix EulerSum Tensor FejerHolder FiniteMin
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- **A time-integrated form bound.** -/
theorem iint_form {n M : ℕ} [NeZero M] {F : ℝ → Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ}
    (hF : Continuous F) {T : ℝ} (hT : 0 ≤ T) (v : SlabCoord (Site n M) → ℝ) {c : ℝ}
    (h : ∀ t ∈ Set.Icc 0 T,|bil (F t) v v| ≤ c) : |bil (∫ t in (0:ℝ)..T,F t) v v| ≤ T*c := by
  have hc : ∀ a b,Continuous fun t => v a*F t a b*v b := fun a b =>
    (continuous_const.mul ((continuous_apply b).comp ((continuous_apply a).comp hF))).mul continuous_const
  have e : bil (∫ t in (0:ℝ)..T,F t) v v=∫ t in (0:ℝ)..T,bil (F t) v v := by
    simp only [bil]
    rw [intervalIntegral.integral_finset_sum fun a _ => (continuous_finset_sum _ fun b _ => hc a b).intervalIntegrable _ _]
    refine sum_congr rfl fun a _ => ?_
    rw [intervalIntegral.integral_finset_sum fun b _ => (hc a b).intervalIntegrable _ _]
    refine sum_congr rfl fun b _ => ?_
    rw [mat_iint_apply hF,intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul]
  rw [e]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=T) (C:=c)
    (f:=fun t => bil (F t) v v) (fun t ht => by
      rw [Set.uIoc_of_le hT] at ht
      exact h t ⟨ht.1.le,ht.2⟩)
  rw [Real.norm_eq_abs,sub_zero,abs_of_nonneg hT] at this
  linarith

/-- **`ret2_sym` with a form part**: the norm readout for `K_0`, the change `K-K_0` as a form. -/
theorem ret2_symF {ν : ℝ} (p : 0<ν) {ι : Type} [Fintype ι] [DecidableEq ι]
    (g : ι → Bool → SlabWave → ℝ) {L G Gw Lg : ℝ} (hL : 0 ≤ L) (hG : 0 ≤ G)
    (w : ∀ r : Fin 3 → ι,WtOK ν (fun l => g (r l)) Gw) (hLg : 0 ≤ Lg)
    (hLh : ∀ r b x y,|g r b x-g r b y| ≤ Lg*(ch3 x y)^(1/4:ℝ)) (hg : ∀ r s k,g r (!s) (-k)=g r s k) :
    ∃ D : ℝ,0 ≤ D ∧ ∀ {T : ℝ},0 ≤ T → ∀ {ζ : ℝ},0<ζ → ∃ R N : ℕ,∃ C : ℝ,0 ≤ C ∧
      ∀ (φ : ι → ℝ → ℝ),(∀ r,∀ x ∈ Set.Icc (0:ℝ) 1,∀ y ∈ Set.Icc (0:ℝ) 1,|φ r x-φ r y| ≤ L*|x-y|) →
      (∀ r,∀ x ∈ Set.Icc (0:ℝ) 1,|φ r x| ≤ G) →
      ∀ n ≥ N,∀ M (_ : NeZero M) {Nr : ℕ},2*Nr<n+1 → 2*Nr<M →
      ∀ (K K0 : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)
        {j : ℕ} (i : Fin j) (Y : Ten (SlabCoord (Site n M)) j) {E1 F1 : ℝ},
      ‖legOp (K0-∑ r : Fin 3 → ι,posJ (fun x => φ (r 0) x*φ (r 1) x*φ (r 2) x)*
        cut3 ν (fun l b => rcw (g (r l) b)) T) i Y‖ ≤ E1 →
      |inner ℝ Y (legOp (K-K0) i Y)| ≤ F1 →
      |inner ℝ Y (legOp K i Y)-∑ r : Fin 3 → ι,inner ℝ (legOp (quantSymC (n:=n) (M:=M)
          (fun _ : Unit => fun x => φ (r 0) x*φ (r 1) x*φ (r 2) x) (fun _ s k => jLim ν (fun l => g (r l)) s k)) i Y) Y-
        inner ℝ Y (legOp (∑ r : Fin 3 → ι,posJ (fun x => φ (r 0) x*φ (r 1) x*φ (r 2) x)*
          (perGen ν n M*HmC ν (c3 ν (fun l b => rcw (g (r l) b)) T)-
            HmC ν (c3 ν (fun l b => rcw (g (r l) b)) T)*perGen ν n M)) i Y)| ≤
        ‖Y‖*E1+F1+∑ r : Fin 3 → ι,(1/2)*(T*rate3 ν Gw Lg T Nr)*
          (‖legOp (posJ (fun x => φ (r 0) x*φ (r 1) x*φ (r 2) x)) i Y‖*‖Y‖)+
        (ζ*‖Y‖^2+C*inner ℝ (legOp (faceBand R) i Y) Y)+D*(1+T)^(-(1:ℝ)/6)*‖Y‖^2 := by
  obtain ⟨D,hD0,hD⟩ := ret2_sym p g hL hG w hLg hLh hg
  refine ⟨D,hD0,fun {T} hT {ζ} hζ => ?_⟩
  obtain ⟨R,N,C,hC0,hR⟩ := hD hT hζ
  refine ⟨R,N,C,hC0,fun φ hφ hφb n hn M _ Nr h1 h2 K K0 j i Y E1 F1 hK hF => ?_⟩
  have b := hR φ hφ hφb n hn M ‹_› h1 h2 K0 i Y hK
  have e : inner ℝ Y (legOp K i Y)=inner ℝ Y (legOp K0 i Y)+inner ℝ Y (legOp (K-K0) i Y) := by
    rw [legOp_sub,ContinuousLinearMap.sub_apply,inner_sub_right]; ring
  rw [e]
  have := abs_add_le (inner ℝ Y (legOp K0 i Y)-∑ r : Fin 3 → ι,inner ℝ (legOp (quantSymC (n:=n) (M:=M)
          (fun _ : Unit => fun x => φ (r 0) x*φ (r 1) x*φ (r 2) x) (fun _ s k => jLim ν (fun l => g (r l)) s k)) i Y) Y-
        inner ℝ Y (legOp (∑ r : Fin 3 → ι,posJ (fun x => φ (r 0) x*φ (r 1) x*φ (r 2) x)*
          (perGen ν n M*HmC ν (c3 ν (fun l b => rcw (g (r l) b)) T)-
            HmC ν (c3 ν (fun l b => rcw (g (r l) b)) T)*perGen ν n M)) i Y)) (inner ℝ Y (legOp (K-K0) i Y))
  have e2 : inner ℝ Y (legOp K0 i Y)+inner ℝ Y (legOp (K-K0) i Y)-∑ r : Fin 3 → ι,inner ℝ (legOp (quantSymC (n:=n) (M:=M)
          (fun _ : Unit => fun x => φ (r 0) x*φ (r 1) x*φ (r 2) x) (fun _ s k => jLim ν (fun l => g (r l)) s k)) i Y) Y-
        inner ℝ Y (legOp (∑ r : Fin 3 → ι,posJ (fun x => φ (r 0) x*φ (r 1) x*φ (r 2) x)*
          (perGen ν n M*HmC ν (c3 ν (fun l b => rcw (g (r l) b)) T)-
            HmC ν (c3 ν (fun l b => rcw (g (r l) b)) T)*perGen ν n M)) i Y)=
      (inner ℝ Y (legOp K0 i Y)-∑ r : Fin 3 → ι,inner ℝ (legOp (quantSymC (n:=n) (M:=M)
          (fun _ : Unit => fun x => φ (r 0) x*φ (r 1) x*φ (r 2) x) (fun _ s k => jLim ν (fun l => g (r l)) s k)) i Y) Y-
        inner ℝ Y (legOp (∑ r : Fin 3 → ι,posJ (fun x => φ (r 0) x*φ (r 1) x*φ (r 2) x)*
          (perGen ν n M*HmC ν (c3 ν (fun l b => rcw (g (r l) b)) T)-
            HmC ν (c3 ν (fun l b => rcw (g (r l) b)) T)*perGen ν n M)) i Y))+inner ℝ Y (legOp (K-K0) i Y) := by ring
  rw [e2]
  linarith

/-- **The face part on one concrete leg**, integrated in time: for `S_w-S_0=∑_{l<N}c_l\mathrm{faceHM}_l`
(`B=(\mathrm{D}U)^T`), `|c_l|≤K_c`, `‖S_w‖,‖S_0‖≤σ_1`, the change of `∫_0^TK(S\,U(t))U(t)^Tdt` is bounded by
`T\frac{3ℓ^2}2[(ηc_W+C_fe^{-2mR}/η)‖v‖^2+\frac{C_f}η⟨v,F_Rv⟩]`, constants uniform in `n,M,ε`. -/
theorem ker_hb_leg {ν : ℝ} (hν : 0<ν) :
    ∃ mr Cx κ β0 : ℝ,0 < mr ∧ 0 ≤ Cx ∧ 0 ≤ κ ∧ 0 ≤ β0 ∧
      ∀ (n M : ℕ) [NeZero M] {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<ν^4) (N : ℕ) (c : ℕ → ℝ) {Kc σ₁ η : ℝ},0<η → 0 ≤ σ₁ →
      ∀ {Sw S0 : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ},(∀ l,|c l| ≤ Kc) →
      Sw-S0=∑ l ∈ range N,c l • faceHM (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ l →
      ‖Sw‖ ≤ σ₁ → ‖S0‖ ≤ σ₁ → ∀ {T : ℝ},0 ≤ T → ∀ (R : ℕ) (v : SlabCoord (Site n M) → ℝ),
      let U := hartreeEnergyRoot n M hν zero_le_one hε hs
      let ℓ := (1/ν)^2*σ₁
      let cW := 2*N*((β0+1)^N*(1/ν))^2
      let Cf := 2*N*(Kc/2)^2*(2*(2*(Cx*(κ+1)^N))^2*faceC (2*mr))
      |bil ((∫ t in (0:ℝ)..T,kerM U⁻¹ (Sw*oneLegMat U t)*(oneLegMat U t)ᵀ)-
          ∫ t in (0:ℝ)..T,kerM U⁻¹ (S0*oneLegMat U t)*(oneLegMat U t)ᵀ) v v| ≤
        T*(3*ℓ^2/2*((η*cW+Cf*Real.exp (-(2*mr)*R)/η)*∑ z,v z^2+Cf/η*bil (faceBand (n:=n) (M:=M) R) v v)) := by
  obtain ⟨mr,Cx,κ,hm,hCx,hκ,hX⟩ := rowB_decay hν
  refine ⟨mr,Cx,κ,driftCost ν 1,hm,hCx,hκ,zero_le_one.trans (drift_cost_one zero_le_one),?_⟩
  intro n M _ ε hε hs N c Kc σ₁ η hη hσ₁ Sw S0 hc hS hSw hS0 T hT R v U ℓ cW Cf
  set B := (energyDriftMatrix U)ᵀ
  have hβ0 : 0 ≤ driftCost ν 1 := zero_le_one.trans (drift_cost_one zero_le_one)
  have hβ : ‖B‖ ≤ driftCost ν 1 := by
    simp only [B]; rw [transpose_norm192]
    exact op192 hβ0 (energy_drift_bound hν zero_le_one hε hs)
  have hA : ‖U⁻¹‖ ≤ 1/ν := hinv_norm hν hε hs
  have hsym : Uᵀ=U := hroot_symm hν zero_le_one hε hs
  have cS := mcont_continuous (retW_mcont U⁻¹ Sw (oneLeg_mcont U))
  have c0 := mcont_continuous (retW_mcont U⁻¹ S0 (oneLeg_mcont U))
  rw [← intervalIntegral.integral_sub (cS.intervalIntegrable _ _) (c0.intervalIntegrable _ _)]
  refine iint_form (cS.sub c0) hT v fun t ht => ?_
  have hE : ‖oneLegMat U t‖ ≤ 1 := oneLeg_norm hsym ht.1
  have hpow : ∀ k ≤ N,‖B^k‖ ≤ (driftCost ν 1+1)^N := by
    intro k hk
    have h1 : ‖B^k‖ ≤ (driftCost ν 1+1)^k := by
      rcases Nat.eq_zero_or_pos k with h|h
      · subst h; rw [pow_zero,pow_zero]; exact opn_one_le
      · exact (norm_pow_le' _ h).trans (pow_le_pow_left₀ (norm_nonneg _) (by linarith) k)
    exact h1.trans (pow_le_pow_right₀ (by linarith) hk)
  have hW : ∀ k ≤ N,‖B^k*oneLegMat U t*(rowsF U⁻¹)ᵀ‖ ≤ (driftCost ν 1+1)^N*(1/ν) := by
    intro k hk
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    rw [opn_tr]
    have h1 : ‖B^k*oneLegMat U t‖ ≤ (driftCost ν 1+1)^N :=
      (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul (hpow k hk) hE (norm_nonneg _) (by positivity)).trans_eq (mul_one _))
    exact mul_le_mul h1 ((rowsF_norm _).trans hA) (norm_nonneg _) (by positivity)
  have hXk : ∀ k ≤ N,∀ x f,|(rowsF U⁻¹*(B^k)ᵀ) x f| ≤ Cx*(κ+1)^N*Real.exp (-(mr*coordDist (Sum.inl x) f)) := by
    intro k hk x f
    refine (hX n M hε hs k x f).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hCx) (Real.exp_pos _).le)
    calc κ^k ≤ (κ+1)^k := pow_le_pow_left₀ hκ (by linarith) k
      _ ≤ _ := pow_le_pow_right₀ (by linarith) hk
  have hLn : ∀ X : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ,‖X‖ ≤ σ₁ → ‖lineM U⁻¹ (X*oneLegMat U t)‖ ≤ ℓ :=
    fun X hX' => (line_norm _ _).trans (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hA 2)
      ((Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul hX' hE (norm_nonneg _) hσ₁).trans_eq (mul_one _)))
      (norm_nonneg _) (by positivity))
  have key := ker_hb U⁻¹ (E:=oneLegMat U t) hm (by positivity) hη (by positivity) hS hc hXk hW
    (hLn Sw hSw) (hLn S0 hS0) hE R v
  simp only at key
  refine (le_of_eq ?_).trans key
  congr 1

set_option maxHeartbeats 4000000 in
/-- **le:dir-return, second line, on the tensor, with a face part of the weight** `S_w-S_0`. -/
theorem ret2_tenF {ν : ℝ} (p : 0<ν) {ι : Type} [Fintype ι] [DecidableEq ι]
    (g : ι → Bool → SlabWave → ℝ) {L G Gw Lg : ℝ} (hL : 0 ≤ L) (hG : 0 ≤ G)
    (w : ∀ r : Fin 3 → ι,WtOK ν (fun l => g (r l)) Gw) (hLg : 0 ≤ Lg)
    (hLh : ∀ r b x y,|g r b x-g r b y| ≤ Lg*(ch3 x y)^(1/4:ℝ)) (hg : ∀ r s k,g r (!s) (-k)=g r s k) :
    ∃ D : ℝ,0 ≤ D ∧ ∀ {T : ℝ},0 ≤ T → ∀ {ζ : ℝ},0<ζ → ∃ R N : ℕ,∃ C : ℝ,0 ≤ C ∧
      ∀ (φ : ι → ℝ → ℝ),(∀ r,∀ x ∈ Set.Icc (0:ℝ) 1,∀ y ∈ Set.Icc (0:ℝ) 1,|φ r x-φ r y| ≤ L*|x-y|) →
      (∀ r,∀ x ∈ Set.Icc (0:ℝ) 1,|φ r x| ≤ G) →
      ∀ n ≥ N,∀ M (_ : NeZero M) {Nr : ℕ},2*Nr<n+1 → 2*Nr<M →
      ∀ {Sw : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ},Sw.PosSemidef →
      ∀ (S0 Dt : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) (Ur : Matrix (Site n M) (Site n M) ℝ) (i : ℕ)
        (Z : Ten (SlabCoord (Site n M)) (2*i+4)) (Ef Ff : Fin (2*i+4) → Ten (SlabCoord (Site n M)) (2*i+4) → ℝ),
      (∀ h Y,‖legOp ((∫ t in (0)..T,kerM Ur⁻¹ (S0*flowMat Dt t)*(flowMat Dt t)ᵀ)-
        ∑ r : Fin 3 → ι,posJ (fun x => φ (r 0) x*φ (r 1) x*φ (r 2) x)*
          cut3 ν (fun l b => rcw (g (r l) b)) T) h Y‖ ≤ Ef h Y) →
      (∀ h Y,|inner ℝ Y (legOp ((∫ t in (0)..T,kerM Ur⁻¹ (Sw*flowMat Dt t)*(flowMat Dt t)ᵀ)-
        ∫ t in (0)..T,kerM Ur⁻¹ (S0*flowMat Dt t)*(flowMat Dt t)ᵀ) h Y)| ≤ Ff h Y) →
      ∃ Y : Fin (2*i+4) → Ten (SlabCoord (Site n M)) (2*i+4),
        (∀ h W,wLeg Sw h W Z=inner ℝ (Y h) (legOp W h (Y h))) ∧ (∀ h,‖Y h‖^2=wLeg Sw h 1 Z) ∧
        |inner ℝ ((∫ t in (0)..T,retG Sw Dt Ur i t) Z) Z-
          6*∑ h,(∑ r : Fin 3 → ι,inner ℝ (legOp (quantSymC (n:=n) (M:=M)
            (fun _ : Unit => fun x => φ (r 0) x*φ (r 1) x*φ (r 2) x)
              (fun _ s k => jLim ν (fun l => g (r l)) s k)) h (Y h)) (Y h)+
            inner ℝ (Y h) (legOp (∑ r : Fin 3 → ι,posJ (fun x => φ (r 0) x*φ (r 1) x*φ (r 2) x)*
              (perGen ν n M*HmC ν (c3 ν (fun l b => rcw (g (r l) b)) T)-
                HmC ν (c3 ν (fun l b => rcw (g (r l) b)) T)*perGen ν n M)) h (Y h)))| ≤
        6*∑ h,(‖Y h‖*Ef h (Y h)+Ff h (Y h)+∑ r : Fin 3 → ι,(1/2)*(T*rate3 ν Gw Lg T Nr)*
            (‖legOp (posJ (fun x => φ (r 0) x*φ (r 1) x*φ (r 2) x)) h (Y h)‖*‖Y h‖)+
          (ζ*‖Y h‖^2+C*inner ℝ (legOp (faceBand R) h (Y h)) (Y h))+D*(1+T)^(-(1:ℝ)/6)*‖Y h‖^2) := by
  obtain ⟨D,hD0,hD⟩ := ret2_symF p g hL hG w hLg hLh hg
  refine ⟨D,hD0,fun {T} hT {ζ} hζ => ?_⟩
  obtain ⟨R,N,C,hC0,hR⟩ := hD hT hζ
  refine ⟨R,N,C,hC0,fun φ hφ hφb n hn M _ Nr h1 h2 Sw hS S0 Dt Ur i Z Ef Ff hE hF => ?_⟩
  obtain ⟨Y,hY,hY2,he⟩ := retG_factor hS Dt Ur i T Z
  refine ⟨Y,hY,hY2,?_⟩
  rw [he,← mul_sub,← sum_sub_distrib,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<6)]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun h _ => ?_)) (by norm_num)
  have b := hR φ hφ hφb n hn M ‹_› h1 h2 _ _ h (Y h) (hE h (Y h)) (hF h (Y h))
  rw [← sub_sub]
  exact b

set_option maxHeartbeats 4000000 in
/-- **le:dir-return, second line, with the concrete transport data and the boundary correction**:
`S_w=S_0+∑_{l<N_b}c_l\mathrm{faceHM}_l`, `S_0` close in norm to `∑φ_rP_r` (`ret2_leg`), the face part a form
(`ker_hb_leg`, `form_lift`). -/
theorem ret2_fullF {ν : ℝ} (p : 0<ν) {σ Qs cs : ℝ} (hσ : 0 ≤ σ) (hQs : 0 ≤ Qs) (hcs : 0<cs)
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
      ∀ {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<ν^4) (Nb : ℕ) (cb : ℕ → ℝ) {Kc η : ℝ},0<η → (∀ l,|cb l| ≤ Kc) →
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
        6*∑ h,(‖Y h‖*(T*(3*((1/ν)^2*σ₁)^2*((1/ν)^2*‖S0-∑ r,posJ (φ r)*P r‖)+
          (Fintype.card ι*((L/n)*La*(2/t0)*(2*(1+1/(t0/2)))^3*σ*(1/ν)))*(3*(Fintype.card ι*G2*((1/ν)^2*σ))^2))*‖Y h‖+
        (Fintype.card ι:ℝ)^3*G2^3*(T*((epsW ν σ*rootShiftC ν ε*(1+T)+Q*Real.exp (T*K)*(1+T)*Real.exp (-c*R2))*‖Y h‖+
          2*((1/ν)^2*σ)^3*∑ l ∈ nearSet (n:=n) R2,‖legOp (layerP (M:=M) l) h (Y h)‖)))+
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
  refine ⟨R,N,C,hC0,fun φ hφ hφb n hn M _ Nr h1 h2 hn0 P Sw hS S0 G2 σ₁ hG2 hσ₁ hPJ hPM hP hP' hPf hPc hSn hS0 hS₁ ε hε hs
    Nb cb Kc η hη hcb hSe R2 R3 i Z => ?_⟩
  intro U cW Cf
  have hE := fun (h : Fin (2*i+4)) (Y : Ten (SlabCoord (Site n M)) (2*i+4)) =>
    hlg n M hn0 φ P (fun r b => rcw (g r b)) S0 hL hG2 hσ₁ hφ hPJ hPM hP hP' hPf hPc hS0 hS₁ hε hs hT R2 h Y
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
