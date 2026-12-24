import SlabHeat3D.M4DirWtCmp

/-!
# M4, pr:dir-energy: paying the face terms with the friction

The face terms of le:dir-return and of (P1), `C‖E_R^{(h)}Z‖^2` and `c‖Z‖^2_{w_σ,h}`, are paid as in
le:dir-transport: by the depth weight of le:dir-face (third bound), whose right side is the face
friction `\mathfrak d_j(Z)` plus `‖(D_b)_h\mathsf C_jZ‖^2` (an `η_*` by the first bound). With the
weight `\frac12\le S\le\frac32` on the other legs (`weight_compare`), `face_pay` gives
`\sum_h(CW_h(E_R)+cW_h(w_σ))\le(\frac32)^{j-1}(Ce^{σR}+c)C_f\sum_h(\mathfrak d+‖(D_b)_h\mathsf CZ‖^2)`.
-/

namespace SlabHeat3D
open Finset Matrix Function Tensor
open scoped RealInnerProductSpace

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {j : ℕ}

theorem inner_diag_leg (w : J → ℝ) (r : Fin j) (Z : Ten J j) :
    ⟪legOp (diagonal w) r Z,Z⟫=∑ a,w (a r)*Z.ofLp a^2 := by
  simp only [PiLp.inner_apply,legOp_diag_apply,rinner]
  exact sum_congr rfl fun a _ => by ring

/-- `E_R≤e^{2κR}D_κ^2` on one leg. -/
theorem band_le_depth (R : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) (r : Fin j) (Z : Ten J j) :
    ⟪legOp (faceBand (n:=n) (M:=M) R) r Z,Z⟫ ≤ Real.exp (2*κ*R)*‖legOp (depthFace (n:=n) (M:=M) κ) r Z‖^2 := by
  unfold faceBand depthFace
  rw [inner_diag_leg,norm_legOp_diag_sq,mul_sum]
  refine sum_le_sum fun a _ => ?_
  have hz : 0 ≤ Z.ofLp a^2 := sq_nonneg _
  split_ifs with h
  · have hd : (endDepth (EulerSum.jSite (a r)).1:ℝ)<R := by exact_mod_cast h
    have e : Real.exp (2*κ*R)*Real.exp (-κ*(endDepth (EulerSum.jSite (a r)).1:ℝ))^2=
        Real.exp (2*κ*(R-endDepth (EulerSum.jSite (a r)).1)) := by
      rw [← Real.exp_nat_mul,← Real.exp_add]; congr 1; push_cast; ring
    have : 1 ≤ Real.exp (2*κ*(R-endDepth (EulerSum.jSite (a r)).1)) :=
      Real.one_le_exp (mul_nonneg (by linarith) (by linarith))
    rw [← mul_assoc,e]; nlinarith
  · rw [zero_mul]; positivity

/-- `w_σ=D_{σ/2}^2` on one leg. -/
theorem faceWt_eq_depth (σ : ℝ) (r : Fin j) (Z : Ten J j) :
    ⟪legOp (wdiag (n:=n) (M:=M) (faceWt σ)) r Z,Z⟫=‖legOp (depthFace (n:=n) (M:=M) (σ/2)) r Z‖^2 := by
  unfold wdiag depthFace
  rw [inner_diag_leg,norm_legOp_diag_sq]
  refine sum_congr rfl fun a _ => ?_
  have e : ∀ z : J,Sum.elim (faceWt (n:=n) (M:=M) σ) (faceWt σ) z=Real.exp (-(σ/2)*(endDepth (EulerSum.jSite z).1:ℝ))^2 := by
    intro z
    rw [← Real.exp_nat_mul]
    rcases z with i|i
    all_goals
      simp only [Sum.elim_inl,Sum.elim_inr,EulerSum.jSite,id,faceWt]
      congr 1
      unfold EulerSum.faceDepth endDepth
      push_cast; ring
  rw [e]

theorem faceBand_psd' (R : ℕ) : (faceBand (n:=n) (M:=M) R).PosSemidef := faceBand_psd R

/-- **The face terms are paid by the friction.** -/
theorem face_pay {S : Matrix J J ℝ} (hS : S.PosSemidef) (hup : ((3/2:ℝ) • (1 : Matrix J J ℝ)-S).PosSemidef)
    {C c σ Cf : ℝ} (hC : 0 ≤ C) (hc : 0 ≤ c) (hσ : 0 ≤ σ) (hCf : 0 ≤ Cf) (R : ℕ) (Z : Ten J j)
    {D : Fin j → ℝ} (hD : ∀ h,‖legOp (depthFace (n:=n) (M:=M) (σ/2)) h Z‖^2 ≤ Cf*D h) :
    ∑ h,(C*wLeg S h (faceBand R) Z+c*wLeg S h (wdiag (faceWt σ)) Z) ≤
      (3/2)^(j-1)*(C*Real.exp (σ*R)+c)*Cf*∑ h,D h := by
  have hlo : (S-(0:ℝ) • (1 : Matrix J J ℝ)).PosSemidef := by rw [zero_smul,sub_zero]; exact hS
  rw [mul_sum]
  refine sum_le_sum fun h _ => ?_
  have a1 := (weight_compare (le_refl 0) hS hup hlo (faceBand_psd R) h Z).2
  have a2 := (weight_compare (le_refl 0) hS hup hlo (wdiag_psd σ) h Z).2
  have b1 := band_le_depth (n:=n) (M:=M) R (κ:=σ/2) (by linarith) h Z
  rw [faceWt_eq_depth] at a2
  have e : Real.exp (2*(σ/2)*R)=Real.exp (σ*R) := by congr 1; ring
  rw [e] at b1
  have e1 : inner ℝ (prodOp (update (fun _ => S) h 1) (legOp (faceBand R) h Z)) Z=wLeg S h (faceBand R) Z := rfl
  have e2 : inner ℝ (prodOp (update (fun _ => S) h 1) (legOp (wdiag (faceWt σ)) h Z)) Z=
    wLeg S h (wdiag (faceWt σ)) Z := rfl
  rw [e1] at a1; rw [e2] at a2
  have hD0 := hD h
  have hp : 0 ≤ ((3/2:ℝ))^(j-1) := by positivity
  have hE : 0 ≤ Real.exp (σ*R) := (Real.exp_pos _).le
  have hn : 0 ≤ ‖legOp (depthFace (n:=n) (M:=M) (σ/2)) h Z‖^2 := sq_nonneg _
  have k1 : wLeg S h (faceBand R) Z ≤ (3/2)^(j-1)*(Real.exp (σ*R)*(Cf*D h)) :=
    a1.trans (mul_le_mul_of_nonneg_left (b1.trans (mul_le_mul_of_nonneg_left hD0 hE)) hp)
  have k2 : wLeg S h (wdiag (faceWt σ)) Z ≤ (3/2)^(j-1)*(Cf*D h) :=
    a2.trans (mul_le_mul_of_nonneg_left hD0 hp)
  have := mul_le_mul_of_nonneg_left k1 hC
  have := mul_le_mul_of_nonneg_left k2 hc
  nlinarith

end SlabHeat3D
