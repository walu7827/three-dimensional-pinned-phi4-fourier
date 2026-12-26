import SlabHeat3D.M4TestLevels
import SlabHeat3D.M4SlabSizes

/-!
# M4: the remainder of the test level inequality is negligible

The remainder `testRem` of `test_levels` is increasing in the sizes `‖Z‖`, `‖\mathsf C_jZ‖`,
`‖\mathsf J_jZ‖` (`testRem_mono`). With `‖Z‖+\sqrt n‖\mathsf C_jZ‖\le F` the periodic generator is
`‖\mathsf J_jZ‖\le \mathrm{cperB}(F)` (`cper_le` at `δ=n^{-1/8}`), and along the sequences, for coarse
`F`, the remainder at `(F,F/\sqrt n,\mathrm{cperB}(F))` is negligible (`negl_testRem`): its insertion
errors are `negl_rhoB` (with the layer bound `negl_layerB` and `negl_cper`) and its level part is
`negl_levelRemB`.
-/

namespace SlabHeat3D
open Filter Topology Finset
noncomputable section

theorem layerB_mono {ν ε : ℝ} {n : ℕ} {δ : ℝ} {j : ℕ} {F F' : ℝ} (hδ : 0 ≤ δ) (hrS : 0 ≤ rootShiftC ν ε)
    (hF : 0 ≤ F) (h : F ≤ F') : layerB ν ε n δ j F ≤ layerB ν ε n δ j F' := by
  unfold layerB
  refine Real.sqrt_le_sqrt ?_
  have h1 : 0 ≤ 4*(Real.sqrt (δ*Real.sqrt (ν^2+12))+1/((n:ℝ)+1)) := by positivity
  have h2 : 0 ≤ F/Real.sqrt n+j*rootShiftC ν ε*F+Real.sqrt j*F*(Real.sqrt (Real.sqrt n))⁻¹ := by positivity
  gcongr

theorem rhoB_mono {j : ℕ} {sa H rC Q κ τ₀ R mL mL' Bd T Cp Cp' F F' : ℝ} (hsa : 0 ≤ sa) (hrC : 0 ≤ rC)
    (hQ : 0 ≤ Q) (hH : 0 ≤ H) (hR : 0 ≤ R) (hBd : 0 ≤ Bd) (hT : 0 ≤ T)
    (hm : mL ≤ mL') (hC : Cp ≤ Cp') (hF : F ≤ F') :
    rhoB j sa H rC Q κ τ₀ R mL Bd T Cp F ≤ rhoB j sa H rC Q κ τ₀ R mL' Bd T Cp' F' := by
  unfold rhoB
  have : 0 ≤ T^(-2:ℝ) := Real.rpow_nonneg hT _
  gcongr

theorem testRho_mono (ν : ℝ) {j n : ℕ} {ε sa H Q κ τ₀ Bd T F F' Fc Fc' Cp Cp' : ℝ} (hν : 0<ν) (hε : 0 ≤ ε)
    (hsa : 0 ≤ sa) (hQ : 0 ≤ Q) (hH : 0 ≤ H) (hBd : 0 ≤ Bd) (hT : 0 ≤ T)
    (hF0 : 0 ≤ F) (hF : F ≤ F') (hFc0 : 0 ≤ Fc) (hFc : Fc ≤ Fc') (hC : Cp ≤ Cp') :
    testRho ν j n ε sa H Q κ τ₀ Bd T F Fc Cp ≤ testRho ν j n ε sa H Q κ τ₀ Bd T F' Fc' Cp' := by
  unfold testRho
  have hrS : 0 ≤ rootShiftC ν ε := by unfold rootShiftC; positivity
  refine rhoB_mono hsa hrS hQ hH (Nat.cast_nonneg _) hBd hT (layerB_mono (by positivity) hrS (by positivity)
    (by gcongr)) hC hF

theorem levelRemB_mono (i : ℕ) {n τ K nε δ Cf D0 b0 κe KC KX F F' Fc Fc' ρ ρ' P P' : ℝ} (hn : 0 ≤ n)
    (hτ : 0 ≤ τ) (hK : 0 ≤ K) (hnε : 0 ≤ nε) (hδ : 0<δ) (hCf : 0 ≤ Cf) (hD0 : 0 ≤ D0) (hb0 : 0 ≤ b0)
    (hκe : 0 ≤ κe) (hKC : 0 ≤ KC) (hKX : 0 ≤ KX) (hF0 : 0 ≤ F) (hF : F ≤ F') (hFc0 : 0 ≤ Fc) (hFc : Fc ≤ Fc')
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ ρ') (hP0 : 0 ≤ P) (hP : P ≤ P') :
    levelRemB i n τ K nε δ Cf D0 b0 κe KC KX F Fc ρ P ≤ levelRemB i n τ K nε δ Cf D0 b0 κe KC KX F' Fc' ρ' P' := by
  unfold levelRemB
  have hF'0 : 0 ≤ F' := hF0.trans hF
  have hρ'0 : 0 ≤ ρ' := hρ0.trans hρ
  gcongr

theorem testRem_mono (ν : ℝ) (i n : ℕ) {ε τ K δ Cf D0 b0 κe KC KX sa H Bd κg τg Qg Bd1 κ1 τ1 Q1 κ2 τ2 Q2 T
    sa' H' T' F F' Fc Fc' Cp Cp' : ℝ} (hν : 0<ν) (hε : 0 ≤ ε) (hτ : 0 ≤ τ) (hK : 0 ≤ K) (hδ : 0<δ)
    (hCf : 0 ≤ Cf) (hD0 : 0 ≤ D0) (hb0 : 0 ≤ b0) (hκe : 0 ≤ κe) (hKC : 0 ≤ KC) (hKX : 0 ≤ KX)
    (hsa : 0 ≤ sa) (hH : 0 ≤ H) (hBd : 0 ≤ Bd) (hQg : 0 ≤ Qg) (hBd1 : 0 ≤ Bd1) (hQ1 : 0 ≤ Q1) (hQ2 : 0 ≤ Q2)
    (hT : 0 ≤ T) (hsa' : 0 ≤ sa') (hH' : 0 ≤ H') (hT' : 0 ≤ T')
    (hF0 : 0 ≤ F) (hF : F ≤ F') (hFc0 : 0 ≤ Fc) (hFc : Fc ≤ Fc') (hCp0 : 0 ≤ Cp) (hC : Cp ≤ Cp') :
    testRem ν i n ε τ K δ Cf D0 b0 κe KC KX sa H Bd κg τg Qg Bd1 κ1 τ1 Q1 κ2 τ2 Q2 T sa' H' T' F Fc Cp ≤
      testRem ν i n ε τ K δ Cf D0 b0 κe KC KX sa H Bd κg τg Qg Bd1 κ1 τ1 Q1 κ2 τ2 Q2 T sa' H' T' F' Fc' Cp' := by
  unfold testRem
  have hrS : 0 ≤ rootShiftC ν ε := by unfold rootShiftC; positivity
  have r0 : ∀ {sa H Q κ τ₀ Bd T : ℝ},0 ≤ sa → 0 ≤ Q → 0 ≤ H → 0 ≤ Bd → 0 ≤ T →
      0 ≤ testRho ν (2*i+4) n ε sa H Q κ τ₀ Bd T F Fc Cp := fun hsa hQ hH hBd hT => by
    unfold testRho
    exact rhoB_nonneg hsa hrS hQ hH hF0 (Real.sqrt_nonneg _) hBd hT hCp0 (Nat.cast_nonneg _)
  have m := fun {sa H Q κ τ₀ Bd T : ℝ} (hsa : 0 ≤ sa) (hQ : 0 ≤ Q) (hH : 0 ≤ H) (hBd : 0 ≤ Bd) (hT : 0 ≤ T) =>
    testRho_mono ν (j:=2*i+4) (n:=n) (κ:=κ) (τ₀:=τ₀) hν hε hsa hQ hH hBd hT hF0 hF hFc0 hFc hC
  have h1 := levelRemB_mono i (n:=n) (τ:=τ) (K:=K) (nε:=n*ε) (δ:=δ) (Cf:=Cf) (D0:=D0) (b0:=b0) (κe:=κe) (KC:=KC)
    (KX:=KX) (Nat.cast_nonneg _) hτ hK (by positivity) hδ hCf hD0 hb0 hκe hKC hKX hF0 hF hFc0 hFc
    (r0 (κ:=κg) (τ₀:=τg) hsa hQg hH hBd hT) (m (κ:=κg) (τ₀:=τg) hsa hQg hH hBd hT)
    (by have := r0 (κ:=κ2) (τ₀:=τ2) hsa hQ2 hH hBd1 hT; have := Real.rpow_nonneg hT (-2:ℝ); positivity)
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hF (by positivity : (0:ℝ) ≤ ((2*i+4:ℕ):ℝ)*Bd1))
      (m (κ:=κ2) (τ₀:=τ2) hsa hQ2 hH hBd1 hT))
      (mul_le_mul_of_nonneg_left hF (by have := Real.rpow_nonneg hT (-2:ℝ); positivity :
        (0:ℝ) ≤ ((2*i+4:ℕ):ℝ)*T^(-2:ℝ))))
  have h2 : 2*b0*((7/4:ℝ)^(2*i+4)*F*(testRho ν (2*i+4) n ε sa H Q1 κ1 τ1 Bd1 T F Fc Cp+
      testRho ν (2*i+4) n ε sa' H' Q1 κ1 τ1 Bd1 T' F Fc Cp)) ≤
      2*b0*((7/4:ℝ)^(2*i+4)*F'*(testRho ν (2*i+4) n ε sa H Q1 κ1 τ1 Bd1 T F' Fc' Cp'+
      testRho ν (2*i+4) n ε sa' H' Q1 κ1 τ1 Bd1 T' F' Fc' Cp')) := by
    have a1 := r0 (κ:=κ1) (τ₀:=τ1) hsa hQ1 hH hBd1 hT
    have a2 := r0 (κ:=κ1) (τ₀:=τ1) hsa' hQ1 hH' hBd1 hT'
    have b1 := m (κ:=κ1) (τ₀:=τ1) hsa hQ1 hH hBd1 hT
    have b2 := m (κ:=κ1) (τ₀:=τ1) hsa' hQ1 hH' hBd1 hT'
    have q0 : (0:ℝ) ≤ (7/4:ℝ)^(2*i+4) := by positivity
    have q1 : (7/4:ℝ)^(2*i+4)*F ≤ (7/4:ℝ)^(2*i+4)*F' := mul_le_mul_of_nonneg_left hF q0
    have q2 := mul_le_mul q1 (add_le_add b1 b2) (add_nonneg a1 a2) (mul_nonneg q0 (hF0.trans hF))
    exact mul_le_mul_of_nonneg_left q2 (by positivity)
  linarith

/-- The bound of `cper_le` at `δ=n^{-1/8}`. -/
def cperB (ν : ℝ) (n j : ℕ) (ε A F : ℝ) : ℝ :=
  F/Real.sqrt n+j*rootShiftC ν ε*F+j*(A*layerB ν ε n ((n:ℝ)^(-(1/8:ℝ))) j F)+
    Real.sqrt j*Real.sqrt (F*(F/Real.sqrt n))

theorem cperB_nonneg {ν : ℝ} (hν : 0<ν) {n j : ℕ} {ε A F : ℝ} (hε : 0 ≤ ε) (hA : 0 ≤ A) (hF : 0 ≤ F) :
    0 ≤ cperB ν n j ε A F := by
  unfold cperB
  have : 0 ≤ rootShiftC ν ε := by unfold rootShiftC; positivity
  have : 0 ≤ layerB ν ε n ((n:ℝ)^(-(1/8:ℝ))) j F := Real.sqrt_nonneg _
  positivity

variable {nS : ℕ → ℕ}

set_option maxHeartbeats 4000000 in
/-- **The remainder of the test level inequality is negligible** at coarse sizes. -/
theorem negl_testRem (hn : Tendsto nS atTop atTop) {ν : ℝ} (hν : 0<ν) (iS : ℕ → ℕ) {A : ℝ}
    (hk : ∀ᶠ k in atTop,(iS k:ℝ)+4 ≤ A*((mStar (nS k):ℝ)+1)) (hi : Coarse nS (fun k => (iS k:ℝ)))
    {τ K δ Cf D0 b0 κe KC KX sa H Bd κg τg Qg Bd1 κ1 τ1 Q1 κ2 τ2 Q2 T Ac ℓ1 : ℝ}
    (hτ : 0 ≤ τ) (hK : 0 ≤ K) (hδ : 0<δ) (hCf : 0 ≤ Cf) (hD0 : 0 ≤ D0) (hb0 : 0 ≤ b0) (hκe : 0 ≤ κe)
    (hKC : 0 ≤ KC) (hKX : 0 ≤ KX) (hsa : 0 ≤ sa) (hH : 0 ≤ H) (hBd : 0 ≤ Bd) (hQg : 0 ≤ Qg) (hκg : 0 ≤ κg)
    (hτg : 0<τg) (hBd1 : 0 ≤ Bd1) (hQ1 : 0 ≤ Q1) (hκ1 : 0 ≤ κ1) (hτ1 : 0<τ1) (hQ2 : 0 ≤ Q2) (hκ2 : 0 ≤ κ2)
    (hτ2 : 0<τ2) (hT : 1 ≤ T) (hAc : 0 ≤ Ac) (hℓ : 0 ≤ ℓ1)
    {εS FS saS' HS' TS' : ℕ → ℝ} (hε0 : ∀ k,0 ≤ εS k) (hnε : ∀ k,(nS k:ℝ)*εS k^2 ≤ ℓ1)
    (hF0 : ∀ k,0 ≤ FS k) (hF : Coarse nS FS)
    (hsa0' : ∀ k,0 ≤ saS' k) (hsa' : Coarse nS saS') (hH0' : ∀ k,0 ≤ HS' k) (hH' : Coarse nS HS')
    (hT' : ∀ k,1 ≤ TS' k) :
    Negl nS (fun k => testRem ν (iS k) (nS k) (εS k) τ K δ Cf D0 b0 κe KC KX sa H Bd κg τg Qg Bd1 κ1 τ1 Q1
      κ2 τ2 Q2 T (saS' k) (HS' k) (TS' k) (FS k) (FS k/Real.sqrt (nS k))
      (cperB ν (nS k) (2*iS k+4) (εS k) Ac (FS k))) := by
  have hj : Coarse nS (fun k => ((2*iS k+4:ℕ):ℝ)) :=
    ((hi.mul hn (Coarse.const hn 2)).add hn (Coarse.const hn 4)).mono
      (Eventually.of_forall fun k => le_of_eq (by push_cast; ring_nf))
  have hF2 : Coarse nS (fun k => FS k+Real.sqrt (nS k)*(FS k/Real.sqrt (nS k))) :=
    (hF.add hn hF).mono (Eventually.of_forall fun k => by
      have : Real.sqrt (nS k)*(FS k/Real.sqrt (nS k)) ≤ FS k := by
        rcases eq_or_lt_of_le (Real.sqrt_nonneg (nS k:ℝ)) with h|h
        · rw [← h]; simp [hF0 k]
        · rw [mul_div_cancel₀ _ h.ne']
      have : 0 ≤ Real.sqrt (nS k)*(FS k/Real.sqrt (nS k)) := by have := hF0 k; positivity
      rw [abs_of_nonneg (by have := hF0 k; positivity),abs_of_nonneg (by have := hF0 k; positivity)]
      linarith)
  have hF20 : ∀ k,0 ≤ FS k+Real.sqrt (nS k)*(FS k/Real.sqrt (nS k)) := fun k => by have := hF0 k; positivity
  have hmL := negl_layerB hn hν (jS := fun k => 2*iS k+4) hℓ hε0 hnε hF20 hF2 hj
  have hCp := negl_cper hn hν (A:=Ac) (jS := fun k => 2*iS k+4) hℓ hε0 hnε hF0 hF hj
  have hρ := fun {Q κ τ₀ Bd : ℝ} (hQ : 0 ≤ Q) (hκ : 0 ≤ κ) (hτ : 0<τ₀) (hBd : 0 ≤ Bd) =>
    negl_rhoB hn (ν:=ν) (fun k => 2*iS k+4) hj (Q:=Q) (κ:=κ) (τ₀:=τ₀) (Bd:=Bd) hQ hκ hτ hBd hℓ hε0 hnε
      (fun _ => hsa) (Coarse.const hn sa) (fun _ => hH) (Coarse.const hn H) hF0 hF hmL hCp (fun _ => hT)
  have hρ' := negl_rhoB hn (ν:=ν) (fun k => 2*iS k+4) hj (Q:=Q1) (κ:=κ1) (τ₀:=τ1) (Bd:=Bd1) hQ1 hκ1 hτ1 hBd1
    hℓ hε0 hnε hsa0' hsa' hH0' hH' hF0 hF hmL hCp hT'
  have hP : Coarse nS (fun k => ((2*iS k+4:ℕ):ℝ)*Bd1*FS k+
      testRho ν (2*iS k+4) (nS k) (εS k) sa H Q2 κ2 τ2 Bd1 T (FS k) (FS k/Real.sqrt (nS k))
        (cperB ν (nS k) (2*iS k+4) (εS k) Ac (FS k))+((2*iS k+4:ℕ):ℝ)*T^(-2:ℝ)*FS k) :=
    (((hj.mul hn (Coarse.const hn Bd1)).mul hn hF).add hn ((hρ hQ2 hκ2 hτ2 hBd1).coarse hn)).add hn
      ((hj.mul hn (Coarse.const hn _)).mul hn hF)
  have h1 := negl_levelRemB hn iS hk (τ:=τ) (K:=K) (δ:=δ) (Cf:=Cf) (D0:=D0) (b0:=b0) (κe:=κe) (KC:=KC) (KX:=KX)
    hℓ hε0 hnε hF hF hP (hρ hQg hκg hτg hBd)
  have h2 : Negl nS (fun k => 2*b0*((7/4:ℝ)^(2*iS k+4)*FS k*
      (testRho ν (2*iS k+4) (nS k) (εS k) sa H Q1 κ1 τ1 Bd1 T (FS k) (FS k/Real.sqrt (nS k))
        (cperB ν (nS k) (2*iS k+4) (εS k) Ac (FS k))+
      testRho ν (2*iS k+4) (nS k) (εS k) (saS' k) (HS' k) Q1 κ1 τ1 Bd1 (TS' k) (FS k) (FS k/Real.sqrt (nS k))
        (cperB ν (nS k) (2*iS k+4) (εS k) Ac (FS k))))) :=
    (((hρ hQ1 hκ1 hτ1 hBd1).add hn hρ').mul_coarse hn
      ((Coarse.const hn (2*b0)).mul hn ((coarse_wpow hn iS (σ:=7/4) (by norm_num) 4 hk).mul hn hF))).mono
      (Eventually.of_forall fun k => le_of_eq (by unfold testRho cperB; congr 1; ring))
  exact (h1.add hn h2).mono (Eventually.of_forall fun k => le_of_eq (by unfold testRem; rfl))

end
end SlabHeat3D
