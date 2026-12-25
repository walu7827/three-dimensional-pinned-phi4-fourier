import SlabHeat3D.M4RetLine1T

/-!
# M4: le:dir-return, first line, on the tensors, for the weight of eq:dir-S

directional.tex, le:dir-return, first line, with `D_T` in place of `𝒫_j`: for `𝒮=S^{⊗j}` with the weight
of eq:dir-S at a reading time `t∈[0,T_0]`,
`|⟨𝒮Z,∑_hD_{T,h}Z⟩+∑_h⟨S_{≠h}[λa]_h⟩_Z|≤2κjN^S+(3/2)^{j-1}∑_h(C‖E_R^{(h)}Z‖^2+c‖Z‖^2_{w,h})`,
`κ=ζ+\text{tail}(T)+\frac{τe_E}2(1+B_d^2)` (`ret_weight_ten`): `ret_weight_leg` on one leg,
`weight_half` and `ret_ten_NS`.
-/

namespace SlabHeat3D
open Finset Matrix Function Tensor EulerSum
open scoped ComplexConjugate Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {ι : Type}

set_option maxHeartbeats 8000000 in
theorem ret_weight_ten {ν : ℝ} (hν : 0<ν) {e0 : ℝ} (he0 : 3*e0<ν^4) (he00 : 0 ≤ e0) (S : Finset ι) {T1 : ℝ}
    (T0 : ℝ) {c d : ι → ℝ × ℝ → ℝ} (hc : ∀ i,PieceSmooth T1 (c i) ∧ PieceSmooth T1 (d i)) (A : ℝ) (R : ℕ)
    (TE TO : ι → SlabWave → ℝ) (hTE : ∀ i k,TE i (-k)=TE i k) (hTO : ∀ i k,TO i (-k)=-TO i k)
    {BT : ℝ} (hBT : ∀ i k,|TE i k| ≤ BT ∧ |TO i k| ≤ BT)
    {τ1 Cn KH : ℝ} (hτ1 : 0 ≤ τ1) (hCn : 0 ≤ Cn) (hKH : 0 ≤ KH) (L : ℕ) {Bd : ℝ} (hBd0 : 0 ≤ Bd)
    (hBd : ∀ T : ℝ,0 ≤ T → ∀ k s,‖dT ν T k s‖ ≤ Bd) :
    ∃ σ K1 Bs G D KA : ℝ,0<σ ∧ 0 ≤ K1 ∧ 0 ≤ D ∧ 0 ≤ KA ∧ ∀ {T : ℝ},0 ≤ T → ∀ {ζ : ℝ},0<ζ →
    ∃ Rr N : ℕ,∃ C C1 α0 : ℝ,0 ≤ C ∧ 0 ≤ C1 ∧ 0<α0 ∧
    ∀ n ≥ N,∀ (M : ℕ) [NeZero M] (ε : ℝ) (hε : 0 ≤ ε) (hs : 3*ε<ν^4),ε ≤ e0 → 2*(R+1)<n+1 →
    ∀ {fE fO : ι → ℤ → Face M → ℝ},(∀ i,PtSum A R (fE i) ∧ PtSum A R (fO i)) →
    (∀ i,∀ k : SlabGrid n M,perHat (wrapP (fE i)) k=TE i (gwv k)) →
    (∀ i,∀ k : SlabGrid n M,perHat (wrapP (fO i)) k=-Complex.I*TO i (gwv k)) →
    ∀ (Hb E : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ),Hbᵀ=Hb → Eᵀ=E →
    (∀ x z,|bil Hb x z| ≤ (KH/2)*(∑ w,x w^2+∑ w,z w^2)) →
    (∀ y,|bil Hb y y| ≤ KH*∑ l ∈ range L,faceMom (hartreeEnergyRoot n M hν zero_le_one hε hs) y l^2) →
    ∀ {eE : ℝ},0 ≤ eE → (∀ x z,|bil E x z| ≤ (eE/2)*(∑ w,x w^2+∑ w,z w^2)) →
    ∀ {τ δ : ℝ},0 ≤ τ → τ ≤ τ1 → 0<δ → τ*K1*(1/n+ε+δ+ε^2) ≤ α0 → τ*(KA+Cn*KH+eE) ≤ 1/2 →
    ∀ t ∈ Set.Icc 0 T0,∀ {j : ℕ} (Z : Ten (SlabCoord (Site n M)) j),
    let Ss := (1/2:ℝ) • ((1+τ • (symA (hartreeEnergyRoot n M hν zero_le_one hε hs) ν S c d fE fO t-Cn • Hb+E))+
        (1+τ • (symA (hartreeEnergyRoot n M hν zero_le_one hε hs) ν S c d fE fO t-Cn • Hb+E))ᵀ)
    let Λ := quantSymC (Sum.elim (fun _ : Unit => fun _ => (1:ℝ)) (gB S c d t))
        (fun p s k => Sum.elim (fun _ : Unit => fun _ _ => (1:ℝ)) (fun q s k => τ*aB ν S TE TO q s k) p s k*
          loss208 ν k)
    let κ := ζ+(1+2*(S.card:ℝ))*((Bs*(D*(1+T)^(-(1:ℝ)/6))/2)*(1+G^2))+(τ*eE/2)*(1+Bd^2)
    |inner ℝ (prodOp (fun _ => Ss) Z) (cSum (DT ν T) Z)+∑ h,wLeg Ss h Λ Z| ≤
      2*κ*j*inner ℝ (prodOp (fun _ => Ss) Z) Z+
        (3/2)^(j-1)*∑ h,(C*inner ℝ (legOp (faceBand Rr) h Z) Z+
          C1*(τ*K1*(1+1/δ))*inner ℝ (legOp (wdiag (faceWt σ)) h Z) Z) := by
  obtain ⟨σ,K1,Bs,G,D,hσ,hK1,hBs,hD,leg2⟩ :=
    ret_weight_leg hν he0 he00 S T0 hc A R TE TO hTE hTO hBT hτ1 hCn hKH L hBd0 hBd
  obtain ⟨KA,hKA0,hKA⟩ := sym_norm hν he00 S T0 hc A R
  refine ⟨σ,K1,Bs,G,D,KA,hσ,hK1,hD,hKA0,fun {T} hT {ζ} hζ => ?_⟩
  obtain ⟨Rr,N,C,C1,α0,hC,hC1,hα0,leg⟩ := leg2 hT hζ
  refine ⟨Rr,N,C,C1,α0,hC,hC1,hα0,?_⟩
  intro n hn M _ ε hε hs heε hR fE fO hf hfE hfO Hb E hHb hE hHo hHf eE heE hEo τ δ hτ hττ hδ hα hsm t ht j Z
  intro Ss Λ κ
  have hSA := (hKA n M ε hε hs heε hR hf t ht).1
  obtain ⟨hlo,hup,hP⟩ := weight_half hSA hCn hτ hHo hEo hsm
  have hSs : Ssᵀ=Ss := by simp only [Ss]; rw [transpose_smul,transpose_add,transpose_transpose,add_comm]
  have hκ : 0 ≤ κ := by
    have : 0 ≤ (1+T)^(-(1:ℝ)/6) := Real.rpow_nonneg (by linarith) _
    have : 0 ≤ (τ*eE/2)*(1+Bd^2) := by positivity
    have : 0 ≤ (1+2*(S.card:ℝ))*((Bs*(D*(1+T)^(-(1:ℝ)/6))/2)*(1+G^2)) := by positivity
    simp only [κ]; linarith
  have hc' : 0 ≤ C1*(τ*K1*(1+1/δ)) := by
    have : 0 ≤ 1/δ := by positivity
    positivity
  exact ret_ten_NS hSs hP hlo hup (faceBand_psd Rr) (wdiag_psd σ) hκ hC hc' (fun v => by
    rw [← wsum_bil,wsum_jSite]
    exact leg n hn M ε hε hs heε hR hf hfE hfO Hb E hHb hE hHo hHf heE hEo hτ hττ hδ hα t ht v) Z

end
end SlabHeat3D
