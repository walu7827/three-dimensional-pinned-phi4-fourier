import SlabHeat3D.M4DirLevelAbs
import SlabHeat3D.M4DirWtCmp
import SlabHeat3D.M4DirLevelK
import SlabHeat3D.M4DirFacePay

/-!
# M4, pr:dir-energy: the energy inequality on one level

directional.tex, proof of pr:dir-energy: "Differentiate with eq:dir-sum. Lemma dir-transport [...],
Lemma dir-return [...], Lemma dir-strict [...]; the face terms are paid by the friction. Hence
`\mathcal H'+ξ_1\sum_ij_iN_i\le Cχ^2+η_*`."

`level_energy` composes the six one-level inputs of `dir_level_combine` (transport `hT`, first line
`hF`, second line `hS`, correction `hK`, weight change `hX`, strict symbol `hP`) with the real-number
absorption `level_absorb_full`, using the weight facts of `level_weights`. The margin `ξ` is uniform in
the degree `j` when `hsmall` holds; the terms carrying `(7/4)^j` sit in `ew=e(7/4)^{j-1}` (`e=κ/n`)
and in the remainders.
-/

namespace SlabHeat3D
open Finset Matrix Tensor
open scoped Matrix.Norms.L2Operator

variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)

/-- **The energy inequality on one level.** -/
theorem level_energy {j : ℕ} {Sn Ss Sn' B X1 Q Λ Kt Cm : Matrix J J ℝ} (Z Pz : Ten J j)
    (hSnT : Snᵀ=Sn) (hSs : Ss.PosSemidef) (hSs2 : ((3/2:ℝ) • (1 : Matrix J J ℝ)-Ss).PosSemidef)
    (hSn : Sn.PosSemidef) (hSn4 : (Sn-(1/4:ℝ) • (1 : Matrix J J ℝ)).PosSemidef)
    (hSn7 : ((7/4:ℝ) • (1 : Matrix J J ℝ)-Sn).PosSemidef)
    (h1 : ‖Ss‖ ≤ 7/4) (h2 : ‖Sn‖ ≤ 7/4) {e : ℝ} (he : ‖Sn-Ss‖ ≤ e)
    {nn s b0 Rise Et E1 E2 EK EX EKr E1r G F WG Bs Bn Bw : ℝ}
    {m C C2 C3 Dn A1 A2 A3 c Dface DH k1 ξ : ℝ}
    (hT : nn*(inner ℝ (prodOp (fun _ => Sn) (cSum B Z)) Z+inner ℝ (prodOp (fun _ => Sn) Z) (cSum B Z))-
      ∑ h,wLeg Sn h Sn' Z ≤ ∑ h,wLeg Sn h (X1+Kt) Z-(Dn-A1)*WG+Et)
    (hEt : Et ≤ A2*F+A3*∑ h,wLeg Sn h 1 Z) (hGW : (1/4:ℝ)^(j-1)*G ≤ WG)
    (hF : |inner ℝ (prodOp (fun _ => Sn) Z) Pz+∑ h,wLeg Ss h Λ Z| ≤ E1)
    (hE1 : E1 ≤ k1*j*inner ℝ (prodOp (fun _ => Ss) Z) Z+DH*(j*G+F)+E1r)
    (hS : Rise ≤ b0*∑ h,(wLeg Ss h Q Z+wLeg Ss h Cm Z)+E2)
    (hK : ∑ h,wLeg Sn h Kt Z+2*b0*∑ h,wLeg Ss h Cm Z ≤ EK)
    (hEK : EK ≤ c*∑ h,wLeg Sn h 1 Z+C2*Bn+C3*Bw+EKr)
    (hX : ∑ h,wLeg Sn h X1 Z ≤ ∑ h,wLeg Ss h X1 Z+EX)
    (hP : ∑ h,wLeg Ss h (X1+(2*b0) • (Q-Λ)) Z ≤ -m*∑ h,wLeg Ss h 1 Z+C*Bs)
    (hs : 0 ≤ s) (hm : 0 ≤ m) (hc : 0 ≤ c) (hG : 0 ≤ G) (hb0 : 0 ≤ b0) (hk1 : 0 ≤ k1) (hA3 : 0 ≤ A3)
    (he0 : 0 ≤ e)
    (hpay : C*Bs+C2*Bn+C3*Bw ≤ Dface*(j*G+F)) (hDn : 0 ≤ Dn-A1)
    (hfric : j*(Dface+2*b0*DH) ≤ (Dn-A1)*(1/4:ℝ)^(j-1))
    (hsmall : m*(2/3)*j*(j*(e*(7/4:ℝ)^(j-1))*4^j)+A3*(4*j)+c*(4*j)+
      2*b0*k1*j*(1+j*(e*(7/4:ℝ)^(j-1))*4^j) ≤ (m*(2/3)-ξ)*j) :
    -∑ h,wLeg Sn h Sn' Z+2*inner ℝ (prodOp (fun _ => Sn) Z) (nn • cSum B Z-s • Z)+
        2*b0*inner ℝ (prodOp (fun _ => Sn) Z) Pz+2*Rise ≤
      -ξ*j*inner ℝ (prodOp (fun _ => Sn) Z) Z+(A2+Dface+2*b0*DH)*F+2*b0*E1r+2*E2+EKr+EX := by
  obtain ⟨w1,w2,w3,w4,w5,w6⟩ := level_weights hSs hSs2 hSn hSn4 hSn7 h1 h2 he Z
  have hcomb := dir_level_combine (n:=nn) (s:=s) (Fr:=(Dn-A1)*WG) hSnT Z Pz hb0 hT hF hS hK hX hP
  exact level_absorb_full hcomb hs w6 hm hc hG hb0 hk1 rfl rfl hEt hEK hE1 hpay hGW hDn hfric w1 w2 w3 w4 w5
    hsmall (by positivity) hA3

/-- **`hT` of `level_energy` from the transport inequality** (`dir_transport_tenC`): its right side
`\sum_hW_h(τ\mathrm{RD}+(B^TK+KB)-\frac1n\mathrm{sym}K')-(n-A_1)\sum_hW_h(Γ)+A_2F+s\sum_hW_h(1)` is the
`hT` shape with `X_1=τ\mathrm{RD}`, `K_t=B^TK+KB-\frac1n\mathrm{sym}K'`, `D_n=n`. -/
theorem level_hT {j : ℕ} {Sn Sn' B RD Kc Kc' Γ : Matrix J J ℝ} (Z : Ten J j) {nn τ A1 A2 s F : ℝ}
    (h : nn*(inner ℝ (prodOp (fun _ => Sn) (cSum B Z)) Z+inner ℝ (prodOp (fun _ => Sn) Z) (cSum B Z))-
      ∑ h,wLeg Sn h Sn' Z ≤
      ∑ h,wLeg Sn h (τ • RD+(Bᵀ*Kc+Kc*B)-(1/nn) • symP Kc') Z-(nn-A1)*∑ h,wLeg Sn h Γ Z+A2*F+
        s*∑ h,wLeg Sn h 1 Z) :
    nn*(inner ℝ (prodOp (fun _ => Sn) (cSum B Z)) Z+inner ℝ (prodOp (fun _ => Sn) Z) (cSum B Z))-
      ∑ h,wLeg Sn h Sn' Z ≤
      ∑ h,wLeg Sn h (τ • RD+(Bᵀ*Kc+Kc*B-(1/nn) • symP Kc')) Z-(nn-A1)*∑ h,wLeg Sn h Γ Z+
        (A2*F+s*∑ h,wLeg Sn h 1 Z) := by
  rw [← add_sub_assoc]; linarith

/-- **`hEK` of `level_energy`** from `level_hK` and the one-leg correction bound `corr_tensor`
(`\sum_hW_h(P)\le\sum_hW_h(c_0I+C_2E_R+C_3w_σ)`): `EK\le cW(1)+C_2W(E_R)+C_3W(w_σ)+E_{Kr}` with
`c=c_0+κ'/n` and `E_{Kr}=2b_0j(jc^{j-1}e‖C_m‖‖Z‖^2)`. -/
theorem level_hEK {j : ℕ} {Sn Ss B K K' Cm P Eb Wb : Matrix J J ℝ} (Z : Ten J j)
    {c e κ' b0 c0 C2 C3 : ℝ}
    (hK : ∑ h,wLeg Sn h (Bᵀ*K+K*B-(1/(n:ℝ)) • symP K') Z+2*b0*∑ h,wLeg Ss h Cm Z ≤
      ∑ h,wLeg Sn h P Z+(1/(n:ℝ))*κ'*∑ h,wLeg Sn h 1 Z+2*b0*(j*(j*c^(j-1)*e*‖Cm‖*‖Z‖^2)))
    (hP : ∑ h,wLeg Sn h P Z ≤ ∑ h,wLeg Sn h (c0 • (1 : Matrix J J ℝ)+C2 • Eb+C3 • Wb) Z) :
    ∑ h,wLeg Sn h (Bᵀ*K+K*B-(1/(n:ℝ)) • symP K') Z+2*b0*∑ h,wLeg Ss h Cm Z ≤
      (c0+κ'/n)*∑ h,wLeg Sn h 1 Z+C2*∑ h,wLeg Sn h Eb Z+C3*∑ h,wLeg Sn h Wb Z+
        2*b0*(j*(j*c^(j-1)*e*‖Cm‖*‖Z‖^2)) := by
  have e1 : ∑ h,wLeg Sn h (c0 • (1 : Matrix J J ℝ)+C2 • Eb+C3 • Wb) Z=
      c0*∑ h,wLeg Sn h 1 Z+C2*∑ h,wLeg Sn h Eb Z+C3*∑ h,wLeg Sn h Wb Z := by
    simp only [wLeg_add,wLeg_smul,sum_add_distrib,← mul_sum]
  rw [e1] at hP
  have e2 : (1/(n:ℝ))*κ'=κ'/n := by ring
  rw [e2] at hK
  nlinarith

/-- **`hpay` of `level_energy`**: the face band of `hP` (weight `S_s`) and the face band and face
weight of `hK` (weight `S_n`), both `\le\frac74`, are paid by `face_pay_c` with one third-bound right side
`F=\sum_hF_h`: `CB_s+C_2B_n+C_3B_w\le D_{\rm face}(jG+F)`,
`D_{\rm face}=(7/4)^{j-1}(Ce^{σR}+C_2e^{σR'}+C_3)C_f`. -/
theorem level_hpay {j : ℕ} {Ss Sn : Matrix J J ℝ} (hSs : Ss.PosSemidef) (hSn : Sn.PosSemidef)
    (hSs7 : ((7/4:ℝ) • (1 : Matrix J J ℝ)-Ss).PosSemidef) (hSn7 : ((7/4:ℝ) • (1 : Matrix J J ℝ)-Sn).PosSemidef)
    {C C2 C3 σ Cf : ℝ} (hC : 0 ≤ C) (hC2 : 0 ≤ C2) (hC3 : 0 ≤ C3) (hσ : 0 ≤ σ) (R R' : ℕ)
    (Z : Ten J j) (F : Fin j → ℝ)
    (hD : ∀ h,‖legOp (depthFace (n:=n) (M:=M) (σ/2)) h Z‖^2 ≤
      Cf*(∑ l,‖legOp (faceGamma (n:=n) (M:=M)) l Z‖^2+F h)) :
    C*∑ h,wLeg Ss h (faceBand R) Z+C2*∑ h,wLeg Sn h (faceBand R') Z+C3*∑ h,wLeg Sn h (wdiag (faceWt σ)) Z ≤
      (7/4:ℝ)^(j-1)*(C*Real.exp (σ*R)+C2*Real.exp (σ*R')+C3)*Cf*
        (j*∑ l,‖legOp (faceGamma (n:=n) (M:=M)) l Z‖^2+∑ h,F h) := by
  have a := face_pay_c hSs (by norm_num) hSs7 hC (le_refl 0) hσ R Z F hD
  have b := face_pay_c hSn (by norm_num) hSn7 hC2 hC3 hσ R' Z F hD
  simp only [zero_mul,add_zero,sum_add_distrib,← mul_sum] at a b
  have e : (7/4:ℝ)^(j-1)*(C*Real.exp (σ*R)+C2*Real.exp (σ*R')+C3)*Cf*
      (j*∑ l,‖legOp (faceGamma (n:=n) (M:=M)) l Z‖^2+∑ h,F h)=
      (7/4:ℝ)^(j-1)*(C*Real.exp (σ*R))*Cf*(j*∑ l,‖legOp (faceGamma (n:=n) (M:=M)) l Z‖^2+∑ h,F h)+
      (7/4:ℝ)^(j-1)*(C2*Real.exp (σ*R')+C3)*Cf*(j*∑ l,‖legOp (faceGamma (n:=n) (M:=M)) l Z‖^2+∑ h,F h) := by ring
  rw [e]; linarith

/-- **The face terms of the first-line reading** (`ret_weight_ten`) in the form `D_H(jG+F)` of `hE1`:
with the third bound `‖(D_{σ/2})_hZ‖^2\le C_f(G+F_h)`,
`\sum_h(C⟨(E_R)_hZ,Z⟩+C'⟨(w_σ)_hZ,Z⟩)\le(Ce^{σR}+C')C_f(jG+\sum_hF_h)`. -/
theorem first_face_pay {j : ℕ} {C C' σ Cf : ℝ} (hC : 0 ≤ C) (hC' : 0 ≤ C') (hσ : 0 ≤ σ) (R : ℕ)
    (Z : Ten J j) (F : Fin j → ℝ)
    (hD : ∀ h,‖legOp (depthFace (n:=n) (M:=M) (σ/2)) h Z‖^2 ≤
      Cf*(∑ l,‖legOp (faceGamma (n:=n) (M:=M)) l Z‖^2+F h)) :
    ∑ h,(C*inner ℝ (legOp (faceBand (n:=n) (M:=M) R) h Z) Z+C'*inner ℝ (legOp (wdiag (n:=n) (M:=M) (faceWt σ)) h Z) Z) ≤
      (C*Real.exp (σ*R)+C')*Cf*(j*∑ l,‖legOp (faceGamma (n:=n) (M:=M)) l Z‖^2+∑ h,F h) := by
  have each : ∀ h,C*inner ℝ (legOp (faceBand (n:=n) (M:=M) R) h Z) Z+
      C'*inner ℝ (legOp (wdiag (n:=n) (M:=M) (faceWt σ)) h Z) Z ≤
      (C*Real.exp (σ*R)+C')*Cf*(∑ l,‖legOp (faceGamma (n:=n) (M:=M)) l Z‖^2+F h) := by
    intro h
    have b1 := band_le_depth (n:=n) (M:=M) R (κ:=σ/2) (by linarith) h Z
    have e : Real.exp (2*(σ/2)*R)=Real.exp (σ*R) := by congr 1; ring
    rw [e] at b1
    rw [faceWt_eq_depth]
    have k1 := mul_le_mul_of_nonneg_left b1 hC
    have k2 := mul_le_mul_of_nonneg_left (hD h) (by positivity : 0 ≤ C*Real.exp (σ*R))
    have k3 := mul_le_mul_of_nonneg_left (hD h) hC'
    nlinarith
  refine (sum_le_sum fun h _ => each h).trans (le_of_eq ?_)
  rw [← mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

end SlabHeat3D
