import SlabHeat3D.M4DirEndChain
import SlabHeat3D.M4GrLoc2
import SlabHeat3D.M4FaceThird

/-!
# M4, pr:dir-energy: the face terms at the endpoints

directional.tex, proof of pr:dir-energy: "(P1) on `P^{1/2}Z` gives `⟨PS_h(0)⟩_Z\ge(1+ξ_0/2)⟨P⟩_Z-η_*`;
the boundary correction `H_b` costs only additive face terms." At a single time the face terms are
read through the face friction: the face band and the face weight by le:dir-face (third bound,
`dir_face_third`), whose right side `\sum_l‖(Γ_p)_lZ‖^2+‖(D_b)_r\mathsf C_jZ‖^2` is at most
`‖Z‖‖\mathsf C_jZ‖+‖\mathsf C_jZ‖^2` by le:gr-layer (first bound, `gr_layer_first`). The boundary
form `H_b` is a finite sum of face forms `‖Γ_p(B_1^*)^ly‖^2`, and since `B_1^*` on one leg commutes
with `\mathsf C_j`, these are at most `‖B_1‖^{2l}‖Z‖‖\mathsf C_jZ‖` (`face_mom_leg`). So the error
reading along the chain is `\le c^{j-1}K(‖Z‖‖\mathsf C_jZ‖+‖\mathsf C_jZ‖^2)` (`end_err_read`): an
`η_*` by (gr-coarse-in).
-/

namespace SlabHeat3D
open Finset Matrix Tensor
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]

/-- **The chain reading is monotone in the form on its leg.** -/
theorem chain_read_mono {j : ℕ} {T : Fin j → Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ}
    (hT : ∀ h,(T h).PosSemidef) (r : Fin j) {E P : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ}
    (hEP : ∀ y,bil E y y ≤ bil P y y) (Z : Ten (SlabCoord (Site n M)) j) :
    inner ℝ (prodOp (Function.update T r E) Z) Z ≤ inner ℝ (prodOp (Function.update T r P) Z) Z := by
  obtain ⟨Y,hY⟩ := prod_factor hT r Z
  rw [hY,hY]
  have key : ∀ X : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ,
      inner ℝ Y (legOp X r Y)=∑ ρ,bil X (fibre r Y ρ) (fibre r Y ρ) := by
    intro X; rw [real_inner_comm,inner_legOp_fibre]; rfl
  rw [key,key]
  exact sum_le_sum fun ρ _ => hEP _

/-- The chain reading is linear in the form on its leg. -/
theorem chain_read_add {j : ℕ} (T : Fin j → Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) (r : Fin j)
    (A B : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) (Z : Ten (SlabCoord (Site n M)) j) :
    inner ℝ (prodOp (Function.update T r (A+B)) Z) Z=
      inner ℝ (prodOp (Function.update T r A) Z) Z+inner ℝ (prodOp (Function.update T r B) Z) Z := by
  rw [prodOp_update_eq,prodOp_update_eq T r A,prodOp_update_eq T r B]
  simp only [ContinuousLinearMap.comp_apply,legOp_add,ContinuousLinearMap.add_apply,map_add,inner_add_left]

/-- The face form `‖Γ_pXy‖^2` as a matrix. -/
def faceForm (X : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) :
    Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ :=
  (faceGamma*X)ᵀ*(faceGamma*X)

theorem faceForm_psd (X : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) : (faceForm X).PosSemidef := by
  have := Matrix.posSemidef_conjTranspose_mul_self (faceGamma (n:=n) (M:=M)*X)
  simpa [faceForm,conjTranspose_eq_transpose_of_trivial] using this

theorem inner_faceForm_leg {j : ℕ} (X : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) (r : Fin j)
    (Z : Ten (SlabCoord (Site n M)) j) :
    inner ℝ (legOp (faceForm X) r Z) Z=‖legOp faceGamma r (legOp X r Z)‖^2 := by
  have e : legOp (faceForm X) r Z=legOp (faceGamma*X)ᵀ r (legOp (faceGamma*X) r Z) := by
    rw [← ContinuousLinearMap.comp_apply,legOp_mul]; rfl
  rw [e,inner_legOp,transpose_transpose,real_inner_comm,real_inner_self_eq_norm_sq,← legOp_mul]; rfl

/-- `‖A^l_rZ‖\le β^l‖Z‖`. -/
theorem legOp_pow_norm {j : ℕ} {A : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ} {β : ℝ} (hβ : 0 ≤ β)
    (hA : ‖A‖ ≤ β) (r : Fin j) (Z : Ten (SlabCoord (Site n M)) j) :
    ∀ l : ℕ,‖legOp (A^l) r Z‖ ≤ β^l*‖Z‖
  | 0 => by simp [legOp_one]
  | l+1 => by
    rw [pow_succ',← legOp_mul,ContinuousLinearMap.comp_apply]
    refine (legOp_norm_mat _ _ _).trans ?_
    have := legOp_pow_norm hβ hA r Z l
    calc ‖A‖*‖legOp (A^l) r Z‖ ≤ β*(β^l*‖Z‖) :=
          mul_le_mul hA this (norm_nonneg _) hβ
      _ = _ := by ring

/-- **A face moment on one leg, pointwise**: `‖Γ_p(B_1^*)^l_rZ‖^2\le β^{2l}‖Z‖‖\mathsf C_jZ‖`. -/
theorem face_mom_leg (hn : 0<n) {U : Matrix (Site n M) (Site n M) ℝ} (hu : Uᵀ=U) {β : ℝ} (hβ : 0 ≤ β)
    (hB : ‖(energyDriftMatrix U)ᵀ‖ ≤ β) {j : ℕ} (r : Fin j) (Z : Ten (SlabCoord (Site n M)) j) (l : ℕ) :
    inner ℝ (legOp (faceForm (((energyDriftMatrix U)ᵀ)^l)) r Z) Z ≤
      β^(2*l)*(‖Z‖*‖cSum (energyDriftMatrix U)ᵀ Z‖) := by
  set A := (energyDriftMatrix U)ᵀ
  set W := legOp (A^l) r Z
  rw [inner_faceForm_leg]
  have g := gr_layer_first hn hu W
  have one : ‖legOp (faceGamma (n:=n) (M:=M)) r W‖^2 ≤ ∑ l,‖legOp (faceGamma (n:=n) (M:=M)) l W‖^2 :=
    single_le_sum (f := fun l => ‖legOp (faceGamma (n:=n) (M:=M)) l W‖^2) (fun _ _ => sq_nonneg _) (mem_univ r)
  have cm : cSum A W=legOp (A^l) r (cSum A Z) := by
    have := comm_leg A (A^l) r Z
    have z : legOp (A*A^l-A^l*A) r=0 := by
      rw [← pow_succ',← pow_succ,sub_self]; ext K a; simp
    rw [z,ContinuousLinearMap.zero_apply] at this
    exact (sub_eq_zero.mp this.symm)
  have h1 := legOp_pow_norm hβ hB r Z l
  have h2 := legOp_pow_norm hβ hB r (cSum A Z) l
  rw [← cm] at h2
  have hb : 0 ≤ β^l := pow_nonneg hβ l
  calc ‖legOp faceGamma r W‖^2 ≤ ‖W‖*‖cSum A W‖ := one.trans g
    _ ≤ (β^l*‖Z‖)*(β^l*‖cSum A Z‖) := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- **le:dir-face (third bound) read pointwise**: `‖(D_κ)_rZ‖^2\le C(‖Z‖‖\mathsf C_jZ‖+‖\mathsf C_jZ‖^2)`. -/
theorem depth_eta (hn : 0<n) {U : Matrix (Site n M) (Site n M) ℝ} (hu : Uᵀ=U) {κ b C : ℝ} (hb : 0 ≤ b) (hC : 0 ≤ C)
    {j : ℕ} (r : Fin j) (Z : Ten (SlabCoord (Site n M)) j)
    (hD : ‖legOp (depthFace (n:=n) (M:=M) κ) r Z‖^2 ≤
        C*(∑ l,‖legOp (faceGamma (n:=n) (M:=M)) l Z‖^2+
          ‖legOp (depthFace (n:=n) (M:=M) b) r (cSum (energyDriftMatrix U)ᵀ Z)‖^2)) :
    ‖legOp (depthFace (n:=n) (M:=M) κ) r Z‖^2 ≤
      C*(‖Z‖*‖cSum (energyDriftMatrix U)ᵀ Z‖+‖cSum (energyDriftMatrix U)ᵀ Z‖^2) := by
  have g := gr_layer_first hn hu Z
  have d := depthFace_contract (n:=n) (M:=M) hb r (cSum (energyDriftMatrix U)ᵀ Z)
  have d2 : ‖legOp (depthFace (n:=n) (M:=M) b) r (cSum (energyDriftMatrix U)ᵀ Z)‖^2 ≤
      ‖cSum (energyDriftMatrix U)ᵀ Z‖^2 := pow_le_pow_left₀ (norm_nonneg _) d 2
  refine hD.trans (mul_le_mul_of_nonneg_left ?_ hC)
  linarith

theorem inner_legOp_sum_range {j : ℕ} (F : ℕ → Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) (r : Fin j)
    (Z : Ten (SlabCoord (Site n M)) j) :
    ∀ L : ℕ,inner ℝ (legOp (∑ l ∈ range L,F l) r Z) Z=∑ l ∈ range L,inner ℝ (legOp (F l) r Z) Z
  | 0 => by simp only [sum_range_zero]; rw [show legOp (0 : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) r=0 by
      ext K a; simp]; simp
  | L+1 => by
    rw [sum_range_succ,sum_range_succ,legOp_add,ContinuousLinearMap.add_apply,inner_add_left,
      inner_legOp_sum_range F r Z L]

theorem psd_sum_range {X : Type*} [Fintype X] (F : ℕ → Matrix X X ℝ) (hF : ∀ l,(F l).PosSemidef) :
    ∀ L : ℕ,(∑ l ∈ range L,F l).PosSemidef
  | 0 => by simp only [sum_range_zero]; exact PosSemidef.zero
  | L+1 => by rw [sum_range_succ]; exact (psd_sum_range F hF L).add (hF L)

/-- **The error reading at an endpoint.** If the one-leg error form is at most
`CE_R+c'w_σ+K\sum_{l<L}‖Γ_p(B_1^*)^ly‖^2` (face band, face weight and the bound of `H_b` from
le:dir-boundary), then along a chain with PSD factors `\le c` its reading is
`\le c^{j-1}((Ce^{σR}+c')C_f+K\sum_{l<L}β^{2l})(‖Z‖‖\mathsf C_jZ‖+‖\mathsf C_jZ‖^2)`. -/
theorem end_err_read (hn : 0<n) {U : Matrix (Site n M) (Site n M) ℝ} (hu : Uᵀ=U) {β : ℝ} (hβ : 0 ≤ β)
    (hB : ‖(energyDriftMatrix U)ᵀ‖ ≤ β) {j : ℕ} {T : Fin j → Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ}
    (hT : ∀ h,(T h).PosSemidef) {c : ℝ} (hc : 0 ≤ c)
    (hTc : ∀ h,(c • (1 : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)-T h).PosSemidef)
    (r : Fin j) (Z : Ten (SlabCoord (Site n M)) j) {C c' σ Cf K : ℝ} (hC : 0 ≤ C) (hc' : 0 ≤ c') (hσ : 0 ≤ σ)
    (hK : 0 ≤ K) (R L : ℕ) {E : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ}
    (hE : ∀ y,bil E y y ≤ bil (C • faceBand R+c' • wdiag (faceWt σ)+
      K • ∑ l ∈ range L,faceForm (((energyDriftMatrix U)ᵀ)^l)) y y)
    (hD : ‖legOp (depthFace (n:=n) (M:=M) (σ/2)) r Z‖^2 ≤
      Cf*(‖Z‖*‖cSum (energyDriftMatrix U)ᵀ Z‖+‖cSum (energyDriftMatrix U)ᵀ Z‖^2)) :
    inner ℝ (prodOp (Function.update T r E) Z) Z ≤
      c^(j-1)*(((C*Real.exp (σ*R)+c')*Cf+K*∑ l ∈ range L,β^(2*l))*
        (‖Z‖*‖cSum (energyDriftMatrix U)ᵀ Z‖+‖cSum (energyDriftMatrix U)ᵀ Z‖^2)) := by
  set P := C • faceBand (n:=n) (M:=M) R+c' • wdiag (faceWt σ)+
      K • ∑ l ∈ range L,faceForm (((energyDriftMatrix U)ᵀ)^l)
  have hP : P.PosSemidef :=
    (((faceBand_psd R).smul hC).add ((wdiag_psd σ).smul hc')).add
      ((psd_sum_range _ (fun l => faceForm_psd _) L).smul hK)
  have m := chain_read_mono hT r hE Z
  have q := chain_err_psd hT hTc hP r Z
  set Q := ‖Z‖*‖cSum (energyDriftMatrix U)ᵀ Z‖+‖cSum (energyDriftMatrix U)ᵀ Z‖^2
  have hQ1 : ‖Z‖*‖cSum (energyDriftMatrix U)ᵀ Z‖ ≤ Q := by simp only [Q]; nlinarith [sq_nonneg ‖cSum (energyDriftMatrix U)ᵀ Z‖]
  have e : inner ℝ (legOp P r Z) Z=C*inner ℝ (legOp (faceBand R) r Z) Z+c'*inner ℝ (legOp (wdiag (faceWt σ)) r Z) Z+
      K*∑ l ∈ range L,inner ℝ (legOp (faceForm (((energyDriftMatrix U)ᵀ)^l)) r Z) Z := by
    simp only [P,legOp_add,legOp_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,inner_add_left,
      real_inner_smul_left]
    rw [inner_legOp_sum_range]
  have b1 := band_le_depth (n:=n) (M:=M) R (κ:=σ/2) (by linarith) r Z
  have e2 : Real.exp (2*(σ/2)*R)=Real.exp (σ*R) := by congr 1; ring
  rw [e2] at b1
  have b2 := faceWt_eq_depth (n:=n) (M:=M) σ r Z
  have b3 : ∑ l ∈ range L,inner ℝ (legOp (faceForm (((energyDriftMatrix U)ᵀ)^l)) r Z) Z ≤ (∑ l ∈ range L,β^(2*l))*Q := by
    rw [sum_mul]
    exact sum_le_sum fun l _ => (face_mom_leg hn hu hβ hB r Z l).trans
      (mul_le_mul_of_nonneg_left hQ1 (pow_nonneg hβ _))
  have hE0 : 0 ≤ Real.exp (σ*R) := (Real.exp_pos _).le
  have hd0 := sq_nonneg ‖legOp (depthFace (n:=n) (M:=M) (σ/2)) r Z‖
  have k1 : C*inner ℝ (legOp (faceBand R) r Z) Z ≤ C*Real.exp (σ*R)*(Cf*Q) := by
    have := mul_le_mul_of_nonneg_left hD hE0
    nlinarith [mul_le_mul_of_nonneg_left (b1.trans this) hC]
  have k2 : c'*inner ℝ (legOp (wdiag (faceWt σ)) r Z) Z ≤ c'*(Cf*Q) := by
    rw [b2]; exact mul_le_mul_of_nonneg_left hD hc'
  have k3 := mul_le_mul_of_nonneg_left b3 hK
  have hpow : 0 ≤ c^(j-1) := pow_nonneg hc _
  refine m.trans (q.trans (mul_le_mul_of_nonneg_left ?_ hpow))
  rw [e]
  nlinarith

/-- **The face form is the squared face moment**: `y^T\,\mathrm{faceForm}((B_1^*)^l)\,y=‖P_l(y)‖^2`. -/
theorem faceForm_faceMom (U : Matrix (Site n M) (Site n M) ℝ) (y : SlabCoord (Site n M) → ℝ) (l : ℕ) :
    bil (faceForm (((energyDriftMatrix U)ᵀ)^l)) y y=faceMom U y l^2 := by
  set X := ((energyDriftMatrix U)ᵀ)^l
  have e1 : bil (faceForm X) y y=∑ x,((faceGamma (n:=n) (M:=M)*X) *ᵥ y) x^2 := by
    rw [faceForm,bil_dot,← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]
    simp only [dotProduct,sq]
  rw [e1,faceMom,EuclideanSpace.norm_eq,Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),← mulVec_mulVec,
    Fintype.sum_sum_type]
  simp only [faceGamma,fromBlocks_mulVec,zero_mulVec,add_zero,zero_add,Sum.elim_inl,Sum.elim_inr,
    Pi.zero_apply,mulVec_diagonal,Real.norm_eq_abs,sq_abs,momL]
  simp [X,sq]

/-- **The boundary form inside the error form**: with `|y^TH_by|\le K_H\sum_{l<L}‖P_l(y)‖^2`
(le:dir-boundary, `dir_trans_ten`), `A+sH_b\le A+|s|K_H\sum_{l<L}\mathrm{faceForm}((B_1^*)^l)`. -/
theorem err_Hb_le {U : Matrix (Site n M) (Site n M) ℝ} {Hb A : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ}
    {KH : ℝ} {L : ℕ} (hH : ∀ y,|bil Hb y y| ≤ KH*∑ l ∈ range L,faceMom U y l^2) (s : ℝ) (y : SlabCoord (Site n M) → ℝ) :
    bil (A+s • Hb) y y ≤ bil (A+(|s| *KH) • ∑ l ∈ range L,faceForm (((energyDriftMatrix U)ᵀ)^l)) y y := by
  have hs : ∀ L' : ℕ,bil (∑ l ∈ range L',faceForm (((energyDriftMatrix U)ᵀ)^l)) y y=∑ l ∈ range L',faceMom U y l^2 := by
    intro L'
    induction L' with
    | zero => simp [bil]
    | succ L' ih => rw [sum_range_succ,bil_add,ih,faceForm_faceMom,sum_range_succ]
  rw [bil_add,bil_add,bil_smul,bil_smul,hs]
  have h1 := hH y
  have h2 : s*bil Hb y y ≤ |s| *|bil Hb y y| := by rw [← abs_mul]; exact le_abs_self _
  have h3 := mul_le_mul_of_nonneg_left h1 (abs_nonneg s)
  linarith

/-- **The endpoint at remaining time `0`, with its errors read**: the one-leg bound of
`end_weight_lower` and the face reading give `N^S\ge q^j‖Z‖^2-jq^jη` with
`η=(\frac32)^{j-1}((Ce^{σR}+c')C_f+|s_H|K_H\sum_{l<L}β^{2l})(‖Z‖‖\mathsf C_jZ‖+‖\mathsf C_jZ‖^2)`. -/
theorem end_lower_eta (hn : 0<n) {U : Matrix (Site n M) (Site n M) ℝ} (hu : Uᵀ=U) {β : ℝ} (hβ : 0 ≤ β)
    (hB : ‖(energyDriftMatrix U)ᵀ‖ ≤ β) {j : ℕ} {S Hb : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ}
    (hS : S.PosSemidef) (hSc : ((3/2:ℝ) • (1 : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)-S).PosSemidef)
    {KH : ℝ} {L : ℕ} (hH : ∀ y,|bil Hb y y| ≤ KH*∑ l ∈ range L,faceMom U y l^2)
    {C c' σ Cf sH : ℝ} (hC : 0 ≤ C) (hc' : 0 ≤ c') (hσ : 0 ≤ σ) (hKH : 0 ≤ KH) (R : ℕ)
    (Z : Ten (SlabCoord (Site n M)) j)
    (hD : ∀ r,‖legOp (depthFace (n:=n) (M:=M) (σ/2)) r Z‖^2 ≤
      Cf*(‖Z‖*‖cSum (energyDriftMatrix U)ᵀ Z‖+‖cSum (energyDriftMatrix U)ᵀ Z‖^2))
    {q : ℝ} (hq1 : 1 ≤ q)
    (hq : ∀ y,q*bil (1 : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) y y-
      bil (C • faceBand R+c' • wdiag (faceWt σ)+sH • Hb) y y ≤ bil S y y)
    (hCf : 0 ≤ Cf) :
    q^j*‖Z‖^2-j*q^j*((3/2:ℝ)^(j-1)*(((C*Real.exp (σ*R)+c')*Cf+(|sH| *KH)*∑ l ∈ range L,β^(2*l))*
        (‖Z‖*‖cSum (energyDriftMatrix U)ᵀ Z‖+‖cSum (energyDriftMatrix U)ᵀ Z‖^2))) ≤ inner ℝ (prodOp (fun _ => S) Z) Z := by
  have hK : 0 ≤ |sH| *KH := mul_nonneg (abs_nonneg _) hKH
  have hQ : 0 ≤ ‖Z‖*‖cSum (energyDriftMatrix U)ᵀ Z‖+‖cSum (energyDriftMatrix U)ᵀ Z‖^2 := by positivity
  refine end_lower_ten hS hq1 (by positivity) hq Z fun k hk => ?_
  have hc := chainW_le (j:=j) hS hSc (by norm_num) k
  exact end_err_read hn hu hβ hB (fun h => (hc h).1) (by norm_num) (fun h => (hc h).2) ⟨k,hk⟩ Z hC hc' hσ hK R L
    (fun y => err_Hb_le hH sH y) (hD _)

/-- **The endpoint at remaining time `T_0`, with its errors read**: `N^S\le q^j‖Z‖^2+jη`. -/
theorem end_upper_eta (hn : 0<n) {U : Matrix (Site n M) (Site n M) ℝ} (hu : Uᵀ=U) {β : ℝ} (hβ : 0 ≤ β)
    (hB : ‖(energyDriftMatrix U)ᵀ‖ ≤ β) {j : ℕ} {S Hb : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ}
    (hS : S.PosSemidef) (hSc : ((3/2:ℝ) • (1 : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)-S).PosSemidef)
    {KH : ℝ} {L : ℕ} (hH : ∀ y,|bil Hb y y| ≤ KH*∑ l ∈ range L,faceMom U y l^2)
    {C c' σ Cf sH : ℝ} (hC : 0 ≤ C) (hc' : 0 ≤ c') (hσ : 0 ≤ σ) (hKH : 0 ≤ KH) (R : ℕ)
    (Z : Ten (SlabCoord (Site n M)) j)
    (hD : ∀ r,‖legOp (depthFace (n:=n) (M:=M) (σ/2)) r Z‖^2 ≤
      Cf*(‖Z‖*‖cSum (energyDriftMatrix U)ᵀ Z‖+‖cSum (energyDriftMatrix U)ᵀ Z‖^2))
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hq : ∀ y,bil S y y ≤ q*bil (1 : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) y y+
      bil (C • faceBand R+c' • wdiag (faceWt σ)+sH • Hb) y y)
    (hCf : 0 ≤ Cf) :
    inner ℝ (prodOp (fun _ => S) Z) Z ≤ q^j*‖Z‖^2+j*((3/2:ℝ)^(j-1)*(((C*Real.exp (σ*R)+c')*Cf+(|sH| *KH)*∑ l ∈ range L,β^(2*l))*
        (‖Z‖*‖cSum (energyDriftMatrix U)ᵀ Z‖+‖cSum (energyDriftMatrix U)ᵀ Z‖^2))) := by
  have hK : 0 ≤ |sH| *KH := mul_nonneg (abs_nonneg _) hKH
  have hQ : 0 ≤ ‖Z‖*‖cSum (energyDriftMatrix U)ᵀ Z‖+‖cSum (energyDriftMatrix U)ᵀ Z‖^2 := by positivity
  refine end_upper_ten hS hq0 hq1 (by positivity) hq Z fun k hk => ?_
  have hc := chainW_le (j:=j) hS hSc (by norm_num) k
  exact end_err_read hn hu hβ hB (fun h => (hc h).1) (by norm_num) (fun h => (hc h).2) ⟨k,hk⟩ Z hC hc' hσ hK R L
    (fun y => err_Hb_le hH sH y) (hD _)

end
end SlabHeat3D
