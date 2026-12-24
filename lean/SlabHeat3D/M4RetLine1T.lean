import SlabHeat3D.M4RetLine1

/-!
# M4: le:dir-return, first line on the tensors, with `N^S`

directional.tex, proof of le:dir-return: "Each one-leg comparison is made on `Y_h=S_{≠h}^{1/2}Z_i`, for
which `\frac12‖Y_h‖^2≤N^S_i≤\frac32‖Y_h‖^2`." For a weight with `\frac12≤S≤\frac32`, a one-leg bound
`|⟨v,SDv⟩+⟨v,Λv⟩|≤κ‖v‖^2+C‖E_Rv‖^2+c‖v‖^2_w` gives
`|⟨𝒮Z,∑_hD_hZ⟩+∑_hW_h(Λ)|≤2κjN^S+(3/2)^{j-1}∑_h(C‖E_R^{(h)}Z‖^2+c‖Z‖^2_{w,h})` (`ret_ten_NS`).
-/

namespace SlabHeat3D
open Finset Matrix Function Tensor EulerSum

variable {J : Type*} [Fintype J] [DecidableEq J] {j : ℕ}

/-- **le:dir-return, first line on the tensors, against `N^S`.** -/
theorem ret_ten_NS {S D Λ : Matrix J J ℝ} (hS : Sᵀ=S) (hP : S.PosSemidef)
    (hlo : (S-(1/2:ℝ) • (1 : Matrix J J ℝ)).PosSemidef) (hup : ((3/2:ℝ) • (1 : Matrix J J ℝ)-S).PosSemidef)
    {F G : Matrix J J ℝ} (hF : F.PosSemidef) (hG : G.PosSemidef) {κ C c : ℝ} (hκ : 0 ≤ κ) (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hleg : ∀ v : J → ℝ,|bil (S*D) v v+bil Λ v v| ≤ κ*∑ x,v x^2+C*bil F v v+c*bil G v v) (Z : Ten J j) :
    |inner ℝ (prodOp (fun _ => S) Z) (cSum D Z)+∑ h,wLeg S h Λ Z| ≤
      2*κ*j*inner ℝ (prodOp (fun _ => S) Z) Z+
        (3/2)^(j-1)*∑ h,(C*inner ℝ (legOp F h Z) Z+c*inner ℝ (legOp G h Z) Z) := by
  have k := ret_first_ten (D:=D) (Λ:=Λ) hS hP (Y:=κ • 1+C • F+c • G) (fun v => by
    rw [bil_add,bil_add,bil_smul,bil_smul,bil_smul,bil_one_sq]; exact hleg v) Z
  refine k.trans ?_
  have hlo' : (S-(0:ℝ) • (1 : Matrix J J ℝ)).PosSemidef := by rw [zero_smul,sub_zero]; exact hP
  have each : ∀ h : Fin j,wLeg S h (κ • 1+C • F+c • G) Z ≤
      2*κ*inner ℝ (prodOp (fun _ => S) Z) Z+(3/2)^(j-1)*(C*inner ℝ (legOp F h Z) Z+c*inner ℝ (legOp G h Z) Z) := by
    intro h
    rw [wLeg_add,wLeg_add,wLeg_smul,wLeg_smul,wLeg_smul]
    have a1 := mul_le_mul_of_nonneg_left (wLeg_one_le hP hlo h Z) hκ
    have a2 := (weight_compare (le_refl 0) hP hup hlo' hF h Z).2
    have a3 := (weight_compare (le_refl 0) hP hup hlo' hG h Z).2
    have b2 := mul_le_mul_of_nonneg_left a2 hC
    have b3 := mul_le_mul_of_nonneg_left a3 hc
    have e2 : inner ℝ (prodOp (update (fun _ => S) h 1) (legOp F h Z)) Z=wLeg S h F Z := rfl
    have e3 : inner ℝ (prodOp (update (fun _ => S) h 1) (legOp G h Z)) Z=wLeg S h G Z := rfl
    rw [e2] at b2; rw [e3] at b3
    nlinarith
  refine (sum_le_sum fun h _ => each h).trans (le_of_eq ?_)
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum]; ring

section weight
open scoped ComplexConjugate Matrix.Norms.L2Operator
variable {ι : Type}

theorem faceBand_psd {n M : ℕ} [NeZero M] (R : ℕ) : (faceBand (n:=n) (M:=M) R).PosSemidef :=
  psd_of_bil (by unfold faceBand; exact diagonal_transpose _) fun y => by
    rw [faceBand_bil]; exact sum_nonneg fun x _ => by split_ifs <;> positivity

theorem wdiag_psd {n M : ℕ} [NeZero M] (σ : ℝ) : (wdiag (n:=n) (M:=M) (faceWt σ)).PosSemidef :=
  psd_of_bil (by unfold wdiag; exact diagonal_transpose _) fun y => by
    rw [← wsum_bil]; exact wsum_nonneg' (fun l => faceWt_nonneg σ l) y

/-- The weight is between `\frac12` and `\frac32` once `τ(‖A_b‖+C_nK_H+e_E)≤\frac12`. -/
theorem weight_half {n M : ℕ} [NeZero M] {SA Hb E : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ}
    {KA KH Cn eE τ : ℝ} (hSA : ‖SA‖ ≤ KA) (hCn : 0 ≤ Cn) (hτ : 0 ≤ τ)
    (hHo : ∀ x z,|bil Hb x z| ≤ (KH/2)*(∑ w,x w^2+∑ w,z w^2))
    (hEo : ∀ x z,|bil E x z| ≤ (eE/2)*(∑ w,x w^2+∑ w,z w^2)) (hsm : τ*(KA+Cn*KH+eE) ≤ 1/2) :
    ((1/2:ℝ) • ((1+τ • (SA-Cn • Hb+E))+(1+τ • (SA-Cn • Hb+E))ᵀ)-(1/2:ℝ) • (1 : Matrix _ _ ℝ)).PosSemidef ∧
    ((3/2:ℝ) • (1 : Matrix _ _ ℝ)-(1/2:ℝ) • ((1+τ • (SA-Cn • Hb+E))+(1+τ • (SA-Cn • Hb+E))ᵀ)).PosSemidef ∧
    ((1/2:ℝ) • ((1+τ • (SA-Cn • Hb+E))+(1+τ • (SA-Cn • Hb+E))ᵀ)).PosSemidef := by
  set Ss := (1/2:ℝ) • ((1+τ • (SA-Cn • Hb+E))+(1+τ • (SA-Cn • Hb+E))ᵀ)
  have hSs : Ssᵀ=Ss := by simp only [Ss]; rw [transpose_smul,transpose_add,transpose_transpose,add_comm]
  have key : ∀ y,|bil Ss y y-∑ x,y x^2| ≤ (1/2)*∑ x,y x^2 := fun y => by
    have e : bil Ss y y-∑ x,y x^2=τ*(bil SA y y-Cn*bil Hb y y+bil E y y) := by
      simp only [Ss]
      rw [bil_symm_part,bil_add,bil_one_sq,bil_smul,bil_add,bil_sub,bil_smul]; ring
    rw [e]
    set Q := ∑ x,y x^2
    have hQ : 0 ≤ Q := sum_nonneg fun x _ => sq_nonneg _
    have a1 := opn_bil_gen SA y y
    have a2 := hHo y y
    have a3 := hEo y y
    have a1' : |bil SA y y| ≤ KA*Q := by
      have := mul_le_mul_of_nonneg_right hSA hQ; nlinarith
    have t1 : |bil SA y y-Cn*bil Hb y y+bil E y y| ≤ (KA+Cn*KH+eE)*Q := by
      have := abs_add_le (bil SA y y-Cn*bil Hb y y) (bil E y y)
      have := abs_sub (bil SA y y) (Cn*bil Hb y y)
      have h2 : |Cn*bil Hb y y| ≤ Cn*(KH*Q) := by
        rw [abs_mul,abs_of_nonneg hCn]; exact mul_le_mul_of_nonneg_left (by linarith) hCn
      nlinarith
    rw [abs_mul,abs_of_nonneg hτ]
    have := mul_le_mul_of_nonneg_left t1 hτ
    have : τ*((KA+Cn*KH+eE)*Q) ≤ (1/2)*Q := by
      have := mul_le_mul_of_nonneg_right hsm hQ; linarith
    linarith
  refine ⟨psd_of_bil (by rw [transpose_sub,hSs,transpose_smul,transpose_one]) fun y => ?_,
    psd_of_bil (by rw [transpose_sub,hSs,transpose_smul,transpose_one]) fun y => ?_,
    psd_of_bil hSs fun y => ?_⟩
  · rw [bil_sub,show bil ((1/2:ℝ) • (1 : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)) y y=
      (1/2)*∑ x,y x^2 by rw [bil_smul,bil_one_sq]]
    have := key y; have := neg_abs_le (bil Ss y y-∑ x,y x^2); linarith
  · rw [bil_sub,show bil ((3/2:ℝ) • (1 : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)) y y=
      (3/2)*∑ x,y x^2 by rw [bil_smul,bil_one_sq]]
    have := key y; have := le_abs_self (bil Ss y y-∑ x,y x^2); linarith
  · have := key y; have := neg_abs_le (bil Ss y y-∑ x,y x^2)
    have : 0 ≤ ∑ x,y x^2 := sum_nonneg fun x _ => sq_nonneg _
    linarith

end weight

end SlabHeat3D
