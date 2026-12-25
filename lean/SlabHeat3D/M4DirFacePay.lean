import SlabHeat3D.M4DirWtCmp
import SlabHeat3D.M4DirIntegrate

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

/-- **The face terms against the face friction**: with le:dir-face (third bound)
`‖(D_{σ/2})_hZ‖^2≤C_f(\sum_l‖Γ_lZ‖^2+F_h)` and the friction lower bound
`(\frac14)^{j-1}\sum_l‖Γ_lZ‖^2\le G` of le:dir-transport (`G=\sum_hW_h(Γ)`), the face terms cost
`(\frac32)^{j-1}(Ce^{σR}+c)C_f(j4^{j-1}G+\sum_hF_h)`. -/
theorem face_absorb {S : Matrix J J ℝ} (hS : S.PosSemidef) (hup : ((3/2:ℝ) • (1 : Matrix J J ℝ)-S).PosSemidef)
    {C c σ Cf G : ℝ} (hC : 0 ≤ C) (hc : 0 ≤ c) (hσ : 0 ≤ σ) (hCf : 0 ≤ Cf) (R : ℕ) (Z : Ten J j) (F : Fin j → ℝ)
    (hD : ∀ h,‖legOp (depthFace (n:=n) (M:=M) (σ/2)) h Z‖^2 ≤
      Cf*(∑ l,‖legOp (faceGamma (n:=n) (M:=M)) l Z‖^2+F h))
    (hG : (1/4:ℝ)^(j-1)*∑ l,‖legOp (faceGamma (n:=n) (M:=M)) l Z‖^2 ≤ G) :
    ∑ h,(C*wLeg S h (faceBand R) Z+c*wLeg S h (wdiag (faceWt σ)) Z) ≤
      (3/2)^(j-1)*(C*Real.exp (σ*R)+c)*Cf*(j*4^(j-1)*G+∑ h,F h) := by
  have h1 := face_pay (n:=n) (M:=M) hS hup hC hc hσ hCf R Z hD
  have e : ∑ h : Fin j,(∑ l,‖legOp (faceGamma (n:=n) (M:=M)) l Z‖^2+F h)=
      j*∑ l,‖legOp (faceGamma (n:=n) (M:=M)) l Z‖^2+∑ h,F h := by
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [e] at h1
  have h4 : ∑ l,‖legOp (faceGamma (n:=n) (M:=M)) l Z‖^2 ≤ 4^(j-1)*G := by
    have hp : (4:ℝ)^(j-1)*(1/4)^(j-1)=1 := by rw [← mul_pow]; norm_num
    have := mul_le_mul_of_nonneg_left hG (by positivity : (0:ℝ) ≤ 4^(j-1))
    rw [← mul_assoc,hp,one_mul] at this; exact this
  have hk : 0 ≤ (3/2:ℝ)^(j-1)*(C*Real.exp (σ*R)+c)*Cf := by positivity
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ hk)
  have := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg j : (0:ℝ) ≤ j)
  linarith

/-- **le:dir-face, first line, squared**: from `\sqrt n\,x\le Q/\sqrt n+\sqrt n\,εc` (`dir_face_first`)
follows `x^2\le2Q^2/n^2+2ε^2c^2`. -/
theorem face_first_sq {n x Q ε c : ℝ} (hn : 0<n) (hx : 0 ≤ x) (hQ : 0 ≤ Q) (hεc : 0 ≤ ε*c)
    (h : Real.sqrt n*x ≤ Q/Real.sqrt n+Real.sqrt n*ε*c) : x^2 ≤ 2*(Q/n)^2+2*(ε*c)^2 := by
  have hs : 0<Real.sqrt n := Real.sqrt_pos.2 hn
  have hx' : x ≤ Q/n+ε*c := by
    have e : Q/Real.sqrt n+Real.sqrt n*ε*c=Real.sqrt n*(Q/n+ε*c) := by
      have : Real.sqrt n*Real.sqrt n=n := Real.mul_self_sqrt hn.le
      field_simp; nlinarith [this]
    rw [e] at h; exact le_of_mul_le_mul_left h hs
  have hq : 0 ≤ Q/n := div_nonneg hQ hn.le
  nlinarith [sq_nonneg (Q/n-ε*c)]

theorem prodOp_update_smul_one (S : Matrix J J ℝ) (h : Fin j) (c : ℝ) :
    prodOp (update (fun _ => S) h (c • (1 : Matrix J J ℝ)))=c • prodOp (update (fun _ => S) h 1) := by
  have e : update (fun _ => S) h (c • (1 : Matrix J J ℝ))=fun k => update (fun _ => (1:ℝ)) h c k •
      update (fun _ => S) h 1 k := by
    funext k
    by_cases hk : k=h
    · subst hk; simp
    · simp [update_of_ne hk]
  rw [e,prodOp_smul]
  congr 1
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ h)]
  rw [Finset.prod_eq_one fun k hk => by rw [update_of_ne (Finset.ne_of_mem_erase hk)]]
  simp

/-- **The weighted norm against one leg's reading**: if `c'I≤S≤cI`,
`c'W_h(1)\le N^S=⟨\mathcal S_jZ,Z⟩\le cW_h(1)`; hence `\sum_hW_h(1)\ge jN^S/c`. -/
theorem wLeg_one_N {S : Matrix J J ℝ} {c c' : ℝ} (hc' : 0 ≤ c') (hS : S.PosSemidef)
    (hup : (c • (1 : Matrix J J ℝ)-S).PosSemidef) (hlo : (S-c' • (1 : Matrix J J ℝ)).PosSemidef)
    (h : Fin j) (Z : Ten J j) :
    c'*wLeg S h 1 Z ≤ inner ℝ (prodOp (fun _ => S) Z) Z ∧ inner ℝ (prodOp (fun _ => S) Z) Z ≤ c*wLeg S h 1 Z := by
  have hw : ∀ a : ℝ,a*wLeg S h 1 Z=inner ℝ (prodOp (update (fun _ => S) h (a • (1 : Matrix J J ℝ))) Z) Z := by
    intro a
    rw [prodOp_update_smul_one,ContinuousLinearMap.smul_apply,real_inner_smul_left,wLeg,legOp_one]; rfl
  have hfix : update (fun _ => S) h S=fun _ => S := by
    funext k; by_cases hk : k=h
    · subst hk; simp
    · simp [update_of_ne hk]
  have hN : inner ℝ (prodOp (fun _ => S) Z) Z=inner ℝ (prodOp (update (fun _ => S) h S) Z) Z := by rw [hfix]
  rw [hw,hw,hN]
  have h1 : (c' • (1 : Matrix J J ℝ)).PosSemidef := PosSemidef.one.smul hc'
  have hz : (S-S).PosSemidef := by rw [sub_self]; exact PosSemidef.zero
  constructor
  · refine prodOp_mono (fun k => ?_) (fun k => ?_) Z
    · by_cases hk : k=h
      · subst hk; rw [update_self]; exact h1
      · rw [update_of_ne hk]; exact hS
    · by_cases hk : k=h
      · subst hk; simp only [update_self]; exact hlo
      · simp only [update_of_ne hk]; exact hz
  · refine prodOp_mono (fun k => ?_) (fun k => ?_) Z
    · by_cases hk : k=h
      · subst hk; rw [update_self]; exact hS
      · simp only [update_of_ne hk]; exact hS
    · by_cases hk : k=h
      · subst hk; simp only [update_self]; exact hup
      · simp only [update_of_ne hk]; exact hz

theorem sum_wLeg_one_N {S : Matrix J J ℝ} {c c' : ℝ} (hc' : 0 ≤ c') (hS : S.PosSemidef)
    (hup : (c • (1 : Matrix J J ℝ)-S).PosSemidef) (hlo : (S-c' • (1 : Matrix J J ℝ)).PosSemidef) (Z : Ten J j) :
    c'*∑ h,wLeg S h 1 Z ≤ j*inner ℝ (prodOp (fun _ => S) Z) Z ∧
      j*inner ℝ (prodOp (fun _ => S) Z) Z ≤ c*∑ h,wLeg S h 1 Z := by
  have e : (j:ℝ)*inner ℝ (prodOp (fun _ => S) Z) Z=∑ _h : Fin j,inner ℝ (prodOp (fun _ => S) Z) Z := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [e,mul_sum,mul_sum]
  exact ⟨sum_le_sum fun h _ => (wLeg_one_N hc' hS hup hlo h Z).1,
    sum_le_sum fun h _ => (wLeg_one_N hc' hS hup hlo h Z).2⟩

section
open scoped Matrix.Norms.L2Operator

/-- **Changing the weight `S_n↔S_s`** in the one-leg readings, summed over the legs (`hX` of
`dir_level_combine`). -/
theorem sum_wLeg_sub_norm {S1 S2 : Matrix J J ℝ} {c : ℝ} (hc : 0 ≤ c) (h1 : ‖S1‖ ≤ c) (h2 : ‖S2‖ ≤ c)
    (hc1 : 1 ≤ c) (X : Matrix J J ℝ) (Z : Ten J j) :
    ∑ h,wLeg S1 h X Z ≤ ∑ h,wLeg S2 h X Z+j*(j*c^(j-1)*‖S1-S2‖*‖X‖*‖Z‖^2) := by
  have : ∑ h,wLeg S1 h X Z-∑ h,wLeg S2 h X Z ≤ ∑ _h : Fin j,j*c^(j-1)*‖S1-S2‖*‖X‖*‖Z‖^2 := by
    rw [← sum_sub_distrib]
    exact sum_le_sum fun h _ => (le_abs_self _).trans (wLeg_sub_norm hc h1 h2 hc1 h X Z)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at this
  linarith

/-- **Changing the weight in `N^S`**: `|N^{S_1}-N^{S_2}|\le j‖S_1-S_2‖c^{j-1}‖Z‖^2`. -/
theorem N_sub_norm {S1 S2 : Matrix J J ℝ} {c : ℝ} (hc : 0 ≤ c) (h1 : ‖S1‖ ≤ c) (h2 : ‖S2‖ ≤ c) (Z : Ten J j) :
    |inner ℝ (prodOp (fun _ => S1) Z) Z-inner ℝ (prodOp (fun _ => S2) Z) Z| ≤ j*‖S1-S2‖*c^(j-1)*‖Z‖^2 := by
  rw [← inner_sub_left]
  refine (abs_real_inner_le_norm _ _).trans ?_
  have := prodOp_sub_norm (fun _ => S1) (fun _ => S2) hc (fun _ => h1) (fun _ => h2) Z
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at this
  have := mul_le_mul_of_nonneg_right this (norm_nonneg Z)
  calc _ ≤ _ := this
    _ = _ := by ring

end

theorem prodOp_ones (Z : Ten J j) : prodOp (fun _ => (1 : Matrix J J ℝ)) Z=Z := by
  ext a
  rw [prodOp_apply,Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    obtain ⟨h,hh⟩ := Function.ne_iff.mp (Ne.symm hb)
    rw [Finset.prod_eq_zero (Finset.mem_univ h) (by rw [Matrix.one_apply_ne hh]),zero_mul]
  · simp

/-- The partial weight `S` on the legs `h<k`, `1` on the others. -/
def chainW (S : Matrix J J ℝ) (k : ℕ) : Fin j → Matrix J J ℝ := fun h => if h.val<k then S else 1

/-- **The leg-by-leg comparison iterated over the legs** (pr:dir-energy, endpoint comparison): if
adding the weight on leg `k` gains the factor `q≥1` up to `η`, then `N^S\ge q^j‖Z‖^2-jq^jη`. -/
theorem chain_lower {S : Matrix J J ℝ} {q η : ℝ} (hq : 1 ≤ q) (hη : 0 ≤ η) (Z : Ten J j)
    (h : ∀ k < j,q*inner ℝ (prodOp (chainW S k) Z) Z-η ≤ inner ℝ (prodOp (chainW S (k+1)) Z) Z) :
    q^j*‖Z‖^2-j*q^j*η ≤ inner ℝ (prodOp (fun _ => S) Z) Z := by
  have h0 : chainW (j:=j) S 0=fun _ => 1 := by funext h; simp [chainW]
  have hj : chainW (j:=j) S j=fun _ => S := by funext h; simp [chainW,h.2]
  have := FiniteMin.iterate_lower (a:=fun k => inner ℝ (prodOp (chainW S k) Z) Z) hq hη j h
  simp only [h0,hj,prodOp_ones,real_inner_self_eq_norm_sq] at this
  exact this

theorem chain_upper {S : Matrix J J ℝ} {q η : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1) (hη : 0 ≤ η) (Z : Ten J j)
    (h : ∀ k < j,inner ℝ (prodOp (chainW S (k+1)) Z) Z ≤ q*inner ℝ (prodOp (chainW S k) Z) Z+η) :
    inner ℝ (prodOp (fun _ => S) Z) Z ≤ q^j*‖Z‖^2+j*η := by
  have h0 : chainW (j:=j) S 0=fun _ => 1 := by funext h; simp [chainW]
  have hj : chainW (j:=j) S j=fun _ => S := by funext h; simp [chainW,h.2]
  have := FiniteMin.iterate_upper (a:=fun k => inner ℝ (prodOp (chainW S k) Z) Z) hq0 hq hη j h
  simp only [h0,hj,prodOp_ones,real_inner_self_eq_norm_sq] at this
  exact this

end SlabHeat3D
