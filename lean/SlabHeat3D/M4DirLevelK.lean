import SlabHeat3D.M4DirLevelP
import SlabHeat3D.M4Ret2TranC

/-!
# M4, pr:dir-energy: the correction against the commutator of the second line (`hK`)

The corrected weight `S_n=S_s+\frac1n\mathrm{sym}K_c` (`dir_transport_tenC`) adds to the transport bound
`\sum_hW^{S_n}_h(B^TK_c+K_cB-\frac1n\mathrm{sym}K_c')`; the second line leaves the commutator
`2b_0\sum_hW^{S_s}_h(C_m)`. With the one-leg bound `B^TK_c+K_cB+2b_0C_m\le P` (`corr_leg`) the sum is
`\le\sum_hW^{S_n}_h(P)` up to the change of weight in the commutator term (`sum_wLeg_sub_norm`) and the
derivative `\frac1n\mathrm{sym}K_c'` paid in operator norm (`level_hK`).
-/

namespace SlabHeat3D
open Finset Matrix Tensor
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]

/-- **`hK` of `dir_level_combine`.** -/
theorem level_hK {j : ℕ} {Sn Ss B K K' Cm P : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ}
    (hSn : Sn.PosSemidef) {c e κ' b0 : ℝ} (hc : 0 ≤ c) (hc1 : 1 ≤ c) (h1 : ‖Sn‖ ≤ c) (h2 : ‖Ss‖ ≤ c)
    (he : ‖Ss-Sn‖ ≤ e) (hb0 : 0 ≤ b0) (hn : 0<n)
    (hX : ∀ y,bil (Bᵀ*K+K*B+(2*b0) • Cm) y y ≤ bil P y y)
    (hK' : ∀ y,|bil (symP K') y y| ≤ κ'*∑ x,y x^2) (Z : Ten (SlabCoord (Site n M)) j) :
    ∑ h,wLeg Sn h (Bᵀ*K+K*B-(1/(n:ℝ)) • symP K') Z+2*b0*∑ h,wLeg Ss h Cm Z ≤
      ∑ h,wLeg Sn h P Z+(1/(n:ℝ))*κ'*∑ h,wLeg Sn h 1 Z+2*b0*(j*(j*c^(j-1)*e*‖Cm‖*‖Z‖^2)) := by
  have m1 : ∀ h,wLeg Sn h (Bᵀ*K+K*B+(2*b0) • Cm) Z ≤ wLeg Sn h P Z := fun h => wLeg_mono_bil hSn hX h Z
  have sw := sum_wLeg_sub_norm hc h2 h1 hc1 Cm Z
  have hw : ∀ h,-(wLeg Sn h (symP K') Z) ≤ κ'*wLeg Sn h 1 Z := fun h =>
    (neg_le_abs _).trans (wLeg_abs_le hSn h hK' Z)
  have e1 : ∀ h,wLeg Sn h (Bᵀ*K+K*B-(1/(n:ℝ)) • symP K') Z=
      wLeg Sn h (Bᵀ*K+K*B+(2*b0) • Cm) Z-2*b0*wLeg Sn h Cm Z-(1/(n:ℝ))*wLeg Sn h (symP K') Z := by
    intro h; simp only [wLeg_sub,wLeg_add,wLeg_smul]; ring
  simp only [e1,sum_sub_distrib]
  have s1 := sum_le_sum fun h (_ : h ∈ univ) => m1 h
  have s3 := sum_le_sum fun h (_ : h ∈ univ) => hw h
  rw [sum_neg_distrib] at s3
  have hn' : (0:ℝ) ≤ 1/(n:ℝ) := by positivity
  have k2 : ‖Ss-Sn‖ ≤ e := he
  have hj : (0:ℝ) ≤ j*c^(j-1)*‖Cm‖*‖Z‖^2 := by positivity
  have sw' : ∑ h,wLeg Ss h Cm Z ≤ ∑ h,wLeg Sn h Cm Z+j*(j*c^(j-1)*e*‖Cm‖*‖Z‖^2) := by
    refine sw.trans ?_
    have : j*c^(j-1)*‖Ss-Sn‖*‖Cm‖*‖Z‖^2 ≤ j*c^(j-1)*e*‖Cm‖*‖Z‖^2 := by gcongr
    have := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg j : (0:ℝ) ≤ j)
    linarith
  have k4 := mul_le_mul_of_nonneg_left sw' (by linarith : (0:ℝ) ≤ 2*b0)
  rw [← mul_sum,← mul_sum]
  rw [← mul_sum] at s3
  have k3' := mul_le_mul_of_nonneg_left s3 hn'
  linarith

/-- **The face terms paid by the friction, for a weight `0\le S\le c`** (`face_pay` has `c=\frac32`):
with le:dir-face (third bound) `‖(D_{σ/2})_hZ‖^2\le C_f(\sum_l‖Γ_lZ‖^2+F_h)`,
`\sum_h(C_1W_h(E_R)+C_2W_h(w_σ))\le c^{j-1}(C_1e^{σR}+C_2)C_f(j\sum_l‖Γ_lZ‖^2+\sum_hF_h)`. -/
theorem face_pay_c {j : ℕ} {S : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ} (hS : S.PosSemidef) {c : ℝ}
    (hc : 0 ≤ c) (hSc : (c • (1 : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)-S).PosSemidef)
    {C1 C2 σ Cf : ℝ} (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hσ : 0 ≤ σ) (R : ℕ)
    (Z : Ten (SlabCoord (Site n M)) j) (F : Fin j → ℝ)
    (hD : ∀ h,‖legOp (depthFace (n:=n) (M:=M) (σ/2)) h Z‖^2 ≤
      Cf*(∑ l,‖legOp (faceGamma (n:=n) (M:=M)) l Z‖^2+F h)) :
    ∑ h,(C1*wLeg S h (faceBand R) Z+C2*wLeg S h (wdiag (faceWt σ)) Z) ≤
      c^(j-1)*(C1*Real.exp (σ*R)+C2)*Cf*(j*∑ l,‖legOp (faceGamma (n:=n) (M:=M)) l Z‖^2+∑ h,F h) := by
  set G := ∑ l,‖legOp (faceGamma (n:=n) (M:=M)) l Z‖^2
  have rd : ∀ (X : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ),X.PosSemidef → ∀ h,
      wLeg S h X Z ≤ c^(j-1)*inner ℝ (legOp X h Z) Z := by
    intro X hX h
    have e : wLeg S h X Z=inner ℝ (prodOp (Function.update (fun _ => S) h X) Z) Z := by
      unfold wLeg; rw [prodOp_update_eq (fun _ => S) h X]; rfl
    rw [e]
    exact chain_err_psd (fun _ => hS) (fun _ => hSc) hX h Z
  have e2 : Real.exp (2*(σ/2)*R)=Real.exp (σ*R) := by congr 1; ring
  have hp : 0 ≤ c^(j-1) := pow_nonneg hc _
  have hE0 : 0 ≤ Real.exp (σ*R) := (Real.exp_pos _).le
  have per : ∀ h,C1*wLeg S h (faceBand R) Z+C2*wLeg S h (wdiag (faceWt σ)) Z ≤
      c^(j-1)*(C1*Real.exp (σ*R)+C2)*(Cf*(G+F h)) := by
    intro h
    have a1 := rd _ (faceBand_psd R) h
    have a2 := rd _ (wdiag_psd σ) h
    have b1 := band_le_depth (n:=n) (M:=M) R (κ:=σ/2) (by linarith) h Z
    rw [e2] at b1
    rw [faceWt_eq_depth] at a2
    have hd := hD h
    have k1 : wLeg S h (faceBand R) Z ≤ c^(j-1)*(Real.exp (σ*R)*(Cf*(G+F h))) :=
      a1.trans (mul_le_mul_of_nonneg_left (b1.trans (mul_le_mul_of_nonneg_left hd hE0)) hp)
    have k2 : wLeg S h (wdiag (faceWt σ)) Z ≤ c^(j-1)*(Cf*(G+F h)) :=
      a2.trans (mul_le_mul_of_nonneg_left hd hp)
    have := mul_le_mul_of_nonneg_left k1 hC1
    have := mul_le_mul_of_nonneg_left k2 hC2
    nlinarith
  refine (sum_le_sum fun h _ => per h).trans (le_of_eq ?_)
  rw [← mul_sum,← mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

/-- **Changing the weight in a pairing**: `|⟨\mathcal S_1Y,X⟩-⟨\mathcal S_2Y,X⟩|\le j‖S_1-S_2‖c^{j-1}‖Y‖‖X‖`. -/
theorem pair_sub_weight {j : ℕ} {S1 S2 : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h1 : ‖S1‖ ≤ c) (h2 : ‖S2‖ ≤ c) (Y X : Ten (SlabCoord (Site n M)) j) :
    |inner ℝ (prodOp (fun _ => S1) Y) X-inner ℝ (prodOp (fun _ => S2) Y) X| ≤ j*‖S1-S2‖*c^(j-1)*‖Y‖*‖X‖ := by
  rw [← inner_sub_left]
  refine (abs_real_inner_le_norm _ _).trans ?_
  have := prodOp_sub_norm (fun _ => S1) (fun _ => S2) hc (fun _ => h1) (fun _ => h2) Y
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at this
  have := mul_le_mul_of_nonneg_right this (norm_nonneg X)
  calc _ ≤ _ := this
    _ = _ := by ring

/-- **`hS` of `dir_level_combine`**: the rise work with the corrected weight `S_n` is the rise work with
`S_s` (`pair_sub_weight`), which `rise_weighted` bounds by `b_0⟨x,Gx⟩+E_r`; the reading of `⟨Gx,x⟩` by
`ret2_concrete` (with `Y_h`) is `\sum_h(W_h(6\sum_rq_r)+W_h(6C_m))` (`ret2_readW`). -/
theorem level_hS {j : ℕ} {Ss : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ}
    (x : Ten (SlabCoord (Site n M)) j) (G : Ten (SlabCoord (Site n M)) j →L[ℝ] Ten (SlabCoord (Site n M)) j)
    (Y : Fin j → Ten (SlabCoord (Site n M)) j) (hY : ∀ h W,wLeg Ss h W x=inner ℝ (Y h) (legOp W h (Y h)))
    {κ : Type} [Fintype κ] (q : κ → Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)
    (Cm : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)
    {Rn Rs b0 Er E' Esw : ℝ} (hb0 : 0 ≤ b0) (hsw : |Rn-Rs| ≤ Esw) (h1 : Rs ≤ b0*inner ℝ x (G x)+Er)
    (h2 : |inner ℝ (G x) x-6*∑ h,(∑ r,inner ℝ (legOp (q r) h (Y h)) (Y h)+inner ℝ (Y h) (legOp Cm h (Y h)))| ≤ E') :
    Rn ≤ b0*∑ h,(wLeg Ss h ((6:ℝ) • ∑ r,q r) x+wLeg Ss h ((6:ℝ) • Cm) x)+(b0*E'+Er+Esw) := by
  rw [ret2_readW x Y hY q Cm,sum_add_distrib] at h2
  have := second_line_hS G x hb0 h1 h2
  have := (abs_le.mp hsw).2
  rw [sum_add_distrib]
  linarith

end
end SlabHeat3D
