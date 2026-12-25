import SlabHeat3D.M4DirLevelEnergy
import SlabHeat3D.M4GrShiftLeg
import SlabHeat3D.M4DirSymRDNorm

/-!
# M4, pr:dir-energy: one level from the raw outputs of its lemmas

`level_full` is `level_energy` with each input taken in the form its lemma produces:
the transport inequality of `dir_transport_tenC` (via `level_hT`), the first-line reading of
`ret_weight_ten` and the leg-wise insertion comparison `gr_shift_leg` (via `hF_leg`, `first_face_pay`),
the second line of `level_hS`, the correction of `level_hK` with `corr_tensor` (via `level_hEK`), the
bounded readout of `symRD_norm` (via `level_hX`), the strict symbol of `level_hP`, and the third
line of le:dir-face for the face payment (`level_hpay`). The conclusion is
`\dots\le-ξjN+(A_2+D_{\rm face}+2b_0D_H)F+\text{remainders}`, all remainders paid by `n`.
-/

namespace SlabHeat3D
open Finset Matrix Tensor
open scoped Matrix.Norms.L2Operator

variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)

set_option maxHeartbeats 2000000 in
/-- **One level of pr:dir-energy from the raw lemma outputs.** -/
theorem level_full {j : ℕ} {Ss Sn Sn' B RD Kc Kc' DT X Λ Q Cm P : Matrix J J ℝ} (Z Pz : Ten J j)
    -- the weights
    (hSnT : Snᵀ=Sn) (hSs : Ss.PosSemidef) (hlo : (Ss-(1/2:ℝ) • (1 : Matrix J J ℝ)).PosSemidef)
    (hup : ((3/2:ℝ) • (1 : Matrix J J ℝ)-Ss).PosSemidef) (hSs7 : ((7/4:ℝ) • (1 : Matrix J J ℝ)-Ss).PosSemidef)
    (hSn : Sn.PosSemidef) (hSn4 : (Sn-(1/4:ℝ) • (1 : Matrix J J ℝ)).PosSemidef)
    (hSn7 : ((7/4:ℝ) • (1 : Matrix J J ℝ)-Sn).PosSemidef)
    (h1 : ‖Ss‖ ≤ 7/4) (h2 : ‖Sn‖ ≤ 7/4) {e : ℝ} (he : ‖Sn-Ss‖ ≤ e)
    -- the face quantities
    (F : Fin j → ℝ) {σ Cf : ℝ} (hσ : 0 ≤ σ)
    (hD : ∀ h,‖legOp (depthFace (n:=n) (M:=M) (σ/2)) h Z‖^2 ≤
      Cf*(∑ l,‖legOp (faceGamma (n:=n) (M:=M)) l Z‖^2+F h))
    -- transport
    {s τ A1 A2 FT : ℝ}
    (hTr : (n:ℝ)*(inner ℝ (prodOp (fun _ => Sn) (cSum B Z)) Z+inner ℝ (prodOp (fun _ => Sn) Z) (cSum B Z))-
      ∑ h,wLeg Sn h Sn' Z ≤
      ∑ h,wLeg Sn h (τ • RD+(Bᵀ*Kc+Kc*B)-(1/(n:ℝ)) • symP Kc') Z-((n:ℝ)-A1)*∑ h,wLeg Sn h faceGamma Z+A2*FT+
        s*∑ h,wLeg Sn h 1 Z)
    (hΓ : (1/4:ℝ)^(j-1)*∑ l,‖legOp (faceGamma (n:=n) (M:=M)) l Z‖^2 ≤ ∑ h,wLeg Sn h faceGamma Z)
    (hFT : FT ≤ ∑ h,F h) (hA2 : 0 ≤ A2)
    -- first line
    {k0 C1 C1' ρ εX : ℝ} {R1n : ℕ} (hC1 : 0 ≤ C1) (hC1' : 0 ≤ C1')
    (h1F : |inner ℝ (prodOp (fun _ => Ss) Z) (cSum DT Z)+∑ h,wLeg Ss h Λ Z| ≤
      k0*j*inner ℝ (prodOp (fun _ => Ss) Z) Z+
        (3/2:ℝ)^(j-1)*∑ h,(C1*inner ℝ (legOp (faceBand (n:=n) (M:=M) R1n) h Z) Z+
          C1'*inner ℝ (legOp (wdiag (n:=n) (M:=M) (faceWt σ)) h Z) Z))
    (hρ : ‖Pz-cSum DT Z-cSum X Z‖ ≤ ρ) (hεX : 0 ≤ εX) (hXv : ∀ v : J → ℝ,∑ x,(X *ᵥ v) x^2 ≤ εX^2*∑ x,v x^2)
    -- second line
    {b0 Rise E2 : ℝ} (hb0 : 0 ≤ b0) (hS : Rise ≤ b0*∑ h,(wLeg Ss h Q Z+wLeg Ss h Cm Z)+E2)
    -- correction
    {κ' c0 C2 C3 : ℝ} {R2 : ℕ} (hC2 : 0 ≤ C2) (hC3 : 0 ≤ C3)
    (hKk : ∑ h,wLeg Sn h (Bᵀ*Kc+Kc*B-(1/(n:ℝ)) • symP Kc') Z+2*b0*∑ h,wLeg Ss h Cm Z ≤
      ∑ h,wLeg Sn h P Z+(1/(n:ℝ))*κ'*∑ h,wLeg Sn h 1 Z+2*b0*(j*(j*(7/4:ℝ)^(j-1)*e*‖Cm‖*‖Z‖^2)))
    (hPc : ∑ h,wLeg Sn h P Z ≤ ∑ h,wLeg Sn h (c0 • (1 : Matrix J J ℝ)+C2 • faceBand R2+C3 • wdiag (faceWt σ)) Z)
    -- the readout
    {KX : ℝ} (hRD : ‖τ • RD‖ ≤ KX)
    -- the strict symbol
    {mP CP : ℝ} {RP : ℕ} (hCP : 0 ≤ CP)
    (hPP : ∑ h,wLeg Ss h (τ • RD+(2*b0) • (Q-Λ)) Z ≤ -mP*∑ h,wLeg Ss h 1 Z+CP*∑ h,wLeg Ss h (faceBand RP) Z)
    -- the numbers
    {ξ : ℝ} (hs : 0 ≤ s) (hm : 0 ≤ mP) (hc : 0 ≤ c0+κ'/n) (hk1 : 0 ≤ k0+Real.sqrt 3*εX) (he0 : 0 ≤ e)
    (hDn : 0 ≤ (n:ℝ)-A1)
    (hfric : j*((7/4:ℝ)^(j-1)*(CP*Real.exp (σ*RP)+C2*Real.exp (σ*R2)+C3)*Cf+
      2*b0*((3/2:ℝ)^(j-1)*((C1*Real.exp (σ*R1n)+C1')*Cf))) ≤ ((n:ℝ)-A1)*(1/4:ℝ)^(j-1))
    (hsmall : mP*(2/3)*j*(j*(e*(7/4:ℝ)^(j-1))*4^j)+s*(4*j)+(c0+κ'/n)*(4*j)+
      2*b0*(k0+Real.sqrt 3*εX)*j*(1+j*(e*(7/4:ℝ)^(j-1))*4^j) ≤ (mP*(2/3)-ξ)*j) :
    -∑ h,wLeg Sn h Sn' Z+2*inner ℝ (prodOp (fun _ => Sn) Z) ((n:ℝ) • cSum B Z-s • Z)+
        2*b0*inner ℝ (prodOp (fun _ => Sn) Z) Pz+2*Rise ≤
      -ξ*j*inner ℝ (prodOp (fun _ => Sn) Z) Z+
        (A2+(7/4:ℝ)^(j-1)*(CP*Real.exp (σ*RP)+C2*Real.exp (σ*R2)+C3)*Cf+
          2*b0*((3/2:ℝ)^(j-1)*((C1*Real.exp (σ*R1n)+C1')*Cf)))*∑ h,F h+
        2*b0*((7/4:ℝ)^j*‖Z‖*ρ+j*e*(7/4:ℝ)^(j-1)*‖Z‖*‖Pz‖)+2*E2+
        2*b0*(j*(j*(7/4:ℝ)^(j-1)*e*‖Cm‖*‖Z‖^2))+j*(j*(7/4:ℝ)^(j-1)*e*KX*‖Z‖^2) := by
  set G := ∑ l,‖legOp (faceGamma (n:=n) (M:=M)) l Z‖^2
  have hG : 0 ≤ G := sum_nonneg fun _ _ => sq_nonneg _
  -- hT
  have hT := level_hT Z hTr
  have hEt : A2*FT+s*∑ h,wLeg Sn h 1 Z ≤ A2*(∑ h,F h)+s*∑ h,wLeg Sn h 1 Z := by
    have := mul_le_mul_of_nonneg_left hFT hA2; linarith
  -- hF
  have hF := hF_leg hSs hlo hup h1 h2 he hεX hXv Z Pz h1F hρ
  have hff := first_face_pay hC1 hC1' hσ R1n Z F hD
  have hE1 : (k0+Real.sqrt 3*εX)*j*inner ℝ (prodOp (fun _ => Ss) Z) Z+
      (3/2:ℝ)^(j-1)*∑ h,(C1*inner ℝ (legOp (faceBand (n:=n) (M:=M) R1n) h Z) Z+
          C1'*inner ℝ (legOp (wdiag (n:=n) (M:=M) (faceWt σ)) h Z) Z)+
      (7/4:ℝ)^j*‖Z‖*ρ+j*e*(7/4:ℝ)^(j-1)*‖Z‖*‖Pz‖ ≤
      (k0+Real.sqrt 3*εX)*j*inner ℝ (prodOp (fun _ => Ss) Z) Z+
        ((3/2:ℝ)^(j-1)*((C1*Real.exp (σ*R1n)+C1')*Cf))*(j*G+∑ h,F h)+
        ((7/4:ℝ)^j*‖Z‖*ρ+j*e*(7/4:ℝ)^(j-1)*‖Z‖*‖Pz‖) := by
    have := mul_le_mul_of_nonneg_left hff (by positivity : (0:ℝ) ≤ (3/2)^(j-1))
    nlinarith
  -- hK
  have hEK := level_hEK Z hKk hPc
  -- hX
  have hX := level_hX h2 h1 he hRD Z
  -- hpay
  have hpay := level_hpay hSs hSn hSs7 hSn7 hCP hC2 hC3 hσ RP R2 Z F hD
  have hpay' : CP*∑ h,wLeg Ss h (faceBand RP) Z+C2*∑ h,wLeg Sn h (faceBand R2) Z+
      C3*∑ h,wLeg Sn h (wdiag (faceWt σ)) Z ≤
      ((7/4:ℝ)^(j-1)*(CP*Real.exp (σ*RP)+C2*Real.exp (σ*R2)+C3)*Cf)*(j*G+∑ h,F h) := by
    refine hpay.trans (le_of_eq ?_); ring
  have hzz : (1/4:ℝ)^(j-1)*G ≤ ∑ h,wLeg Sn h faceGamma Z := hΓ
  have hF2 := hF.trans hE1
  exact level_energy Z Pz hSnT hSs hup hSn hSn4 hSn7 h1 h2 he (G:=G) (F:=∑ h,F h) hT hEt hzz hF2
    le_rfl hS hEK le_rfl hX hPP hs hm hc hG hb0 hk1 hs he0 hpay' hDn hfric hsmall
