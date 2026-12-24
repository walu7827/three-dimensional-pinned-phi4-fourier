import SlabHeat3D.M4DirTensorT

/-!
# M4: le:dir-transport on the slab, ready for tensors

directional.tex, eq:dir-S and le:dir-transport. The realization `A_b` of the paper is "the bounded
self-adjoint one-leg matrix with quadratic form …"; here the weight is the symmetric part
`S=\frac12(S_w+S_w^T)` of `S_w=I+τ(A_b-C_nH_b+δ_b(B_1^{h})^TB_1^{h})`, which has the same quadratic form and
the same `⟨y,D_BSy⟩`. With its time derivative (`symA_deriv`) and `leg_transport`, the one-leg inequality
`nD_BS-∂_tS≤Y` holds as quadratic forms, `Y=τ([v∂_xb]-[∂_tb]+\text{tail}+\text{small}+\text{face})-nΓ`,
and `I/2≤S≤3I/2`: the hypotheses of `tensor_step`.
-/

namespace SlabHeat3D
open Finset Matrix EulerSum Set
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

theorem bil_symm_part (A : Matrix J J ℝ) (y : J → ℝ) : bil ((1/2:ℝ) • (A+Aᵀ)) y y=bil A y y := by
  rw [bil_smul,bil_add,bil_transpose]; ring

theorem drift_symm_part (A B : Matrix J J ℝ) (y : J → ℝ) :
    bil (Bᵀ*((1/2:ℝ) • (A+Aᵀ))+((1/2:ℝ) • (A+Aᵀ))*B) y y=bil (Bᵀ*A+A*B) y y := by
  have t : bil (Bᵀ*Aᵀ+Aᵀ*B) y y=bil (Bᵀ*A+A*B) y y := by
    rw [← bil_transpose]; congr 1
    rw [transpose_add,transpose_mul,transpose_mul,transpose_transpose,transpose_transpose,add_comm]
  rw [mul_smul_comm,smul_mul_assoc,← smul_add,bil_smul,mul_add,add_mul,
    show Bᵀ*A+Bᵀ*Aᵀ+(A*B+Aᵀ*B)=(Bᵀ*A+A*B)+(Bᵀ*Aᵀ+Aᵀ*B) by abel,bil_add,t]; ring

variable {ι : Type}

set_option maxHeartbeats 4000000 in
/-- **le:dir-transport, one leg, in the form used on tensors.** -/
theorem dir_transport {ν : ℝ} (hν : 0<ν) {e0 : ℝ} (he0 : 3*e0<ν^4) (he00 : 0 ≤ e0) (S : Finset ι) {T1 : ℝ}
    (T0 : ℝ) {c d : ι → ℝ × ℝ → ℝ} (hc : ∀ i,PieceSmooth T1 (c i) ∧ PieceSmooth T1 (d i)) (A : ℝ) (R : ℕ) :
    ∃ α σ Kt K0 Kf Cn : ℝ,0<α ∧ 0<σ ∧ 0 ≤ Kt ∧ 0 ≤ K0 ∧ 0 ≤ Kf ∧ 0 ≤ Cn ∧
    ∀ {δb : ℝ},0<δb → ∃ τ1 KH : ℝ,0<τ1 ∧ 0 ≤ KH ∧ ∀ {τ : ℝ},0 ≤ τ → τ ≤ τ1 → ∀ {δ : ℝ},0<δ →
    ∀ (n M : ℕ) [NeZero M] (ε : ℝ) (hε : 0 ≤ ε) (hs : 3*ε<ν^4),ε ≤ e0 → 2*(R+1)<n+1 →
    ∀ {fE fO : ι → ℤ → Face M → ℝ},(∀ i,PtSum A R (fE i) ∧ PtSum A R (fO i) ∧
      (∀ p x,fE i (-p) (-x)=fE i p x) ∧ ∀ p x,fO i (-p) (-x)=-fO i p x) →
    let U := hartreeEnergyRoot n M hν zero_le_one hε hs
    let B := (energyDriftMatrix U)ᵀ
    ∃ Hb : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ,Hbᵀ=Hb ∧
    (∀ x z : SlabCoord (Site n M) → ℝ,|bil Hb x z| ≤ (KH/2)*(∑ w,x w^2+∑ w,z w^2)) ∧
    (∀ y : SlabCoord (Site n M) → ℝ,|bil Hb y y| ≤ KH*∑ l ∈ Finset.range (2*R+5),faceMom U y l^2) ∧
    (∃ cb : ℕ → ℝ,(∀ l,|cb l| ≤ KH) ∧ Hb=∑ l ∈ Finset.range (2*R+3),cb l • faceHM B l) ∧
    let Sw := fun t => 1+τ • (symA U ν S c d fE fO t-Cn • Hb+δb • ((B^(2*R+4))ᵀ*B^(2*R+4)))
    let Ss := fun t => (1/2:ℝ) • (Sw t+(Sw t)ᵀ)
    ∀ t ∈ Set.Icc 0 T0,t ≠ T1 →
    let S' := (1/2:ℝ) • (τ • symAt U ν T1 S c d fE fO t+(τ • symAt U ν T1 S c d fE fO t)ᵀ)
    let Y := τ • (symRD ν T1 S c d fE fO t+((n:ℝ)*ε*Kt) • dWE U (endWeight α)+
      (K0*(1/n+ε+δ+ε^2/δ)) • (wdiag (fun _ => 1)+dWE U (fun _ => 1))+(Kf*(1+1/δ)) • wdiag (faceWt σ))-
      (n:ℝ) • faceGamma
    (Ss t)ᵀ=Ss t ∧ (∀ y,wsum (fun _ => 1) y/2 ≤ bil (Ss t) y y ∧ bil (Ss t) y y ≤ 3/2*wsum (fun _ => 1) y) ∧
    EDeriv Ss S' t ∧ ∀ y,bil ((n:ℝ) • (Bᵀ*Ss t+Ss t*B)-S') y y ≤ bil Y y y := by
  obtain ⟨α,σ,Kt,K0,Kf,Cn,hα,hσ,hKt,hK0,hKf,hCn,lt⟩ := leg_transport hν he0 he00 S T0 hc A R
  refine ⟨α,σ,Kt,K0,Kf,Cn,hα,hσ,hKt,hK0,hKf,hCn,fun {δb} hδb => ?_⟩
  obtain ⟨τ1,KH,hτ1,hKH,lt2⟩ := lt hδb
  refine ⟨τ1,KH,hτ1,hKH,fun {τ} hτ hτ1' {δ} hδ n M _ ε hε hs heε hR fE fO hf => ?_⟩
  obtain ⟨Hb,hHb,hHo,hHf,hHs,lt3⟩ := lt2 hτ hτ1' hδ n M ε hε hs heε hR hf
  refine ⟨Hb,hHb,hHo,hHf,hHs,?_⟩
  intro Sw Ss t ht hT S' Y
  obtain ⟨hb,hm⟩ := lt3 t ht
  have hn : 0<n := by omega
  refine ⟨?_,fun y => ?_,?_,fun y => ?_⟩
  · simp only [Ss,transpose_smul,transpose_add,transpose_transpose,add_comm]
  · simp only [Ss]; rw [bil_symm_part]; exact hb y
  · have h1 := symA_deriv hc (hartreeEnergyRoot n M hν zero_le_one hε hs) ν S fE fO hT
    have h2 : EDeriv Sw (τ • symAt (hartreeEnergyRoot n M hν zero_le_one hε hs) ν T1 S c d fE fO t) t := by
      have := ed_add (ed_const (X:=SlabCoord (Site n M)) (Y:=SlabCoord (Site n M)) (t:=t) 1)
        (ed_smul τ (ed_add (ed_sub h1 (ed_const (Cn • Hb))) (ed_const (δb • (((((energyDriftMatrix
          (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ)^(2*R+4))ᵀ*((energyDriftMatrix
          (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ)^(2*R+4)))))))
      simpa only [zero_add,sub_zero,add_zero] using this
    exact ed_smul _ (ed_add h2 (ed_transpose h2))
  · have k := hm y
    simp only [Ss,S',Y]
    rw [bil_sub,bil_smul,drift_symm_part,bil_symm_part]
    rw [faceMom_sq hn _ y 0,pow_zero,one_mulVec] at k
    simp only [bil_sub,bil_add,bil_smul,← wsum_bil,← wsum_dW] at k ⊢
    linarith only [k]

end
end SlabHeat3D
