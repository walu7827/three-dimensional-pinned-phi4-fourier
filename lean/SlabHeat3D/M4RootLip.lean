import SlabHeat3D.M4GrVSlab

/-!
# M4: operator Lipschitz bound of the square root on a positive spectral interval

growing.tex, le:gr-layer, proof of the second bound: "The skew parts of the
open and free-end one-leg generators differ by `Cε`, by the shift of the
self-consistent stiffness and the operator Lipschitz bound of the square root on
a positive spectral interval".

`root_lipschitz`: for symmetric `P,Q` with `P,Q≥ν` and `|⟨x,(P²-Q²)x⟩|≤δ|x|²`,
`|(P-Q)v|≤δ/(2ν)·|v|`. Proof: `P²-Q²=PX+XQ` with `X=P-Q`; for a unit
eigenvector `u` of `X` with eigenvalue `λ`, `⟨u,(P²-Q²)u⟩=λ(⟨u,Pu⟩+⟨u,Qu⟩)`, so
`2ν|λ|≤δ`; then expand in the eigenbasis of `X`.
-/

namespace SlabHeat3D
open Matrix Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem euc_inner (u w : ι → ℝ) :
    inner ℝ (WithLp.toLp 2 u : EuclideanSpace ℝ ι) (WithLp.toLp 2 w)=u ⬝ᵥ w := by
  simp [PiLp.inner_apply,dotProduct,mul_comm]

theorem herm_of_symm {X : Matrix ι ι ℝ} (h : Xᵀ=X) : X.IsHermitian := by
  simpa [Matrix.IsHermitian,conjTranspose_eq_transpose_of_trivial] using h

/-- Spectral form of a symmetric bilinear form. -/
theorem spectral_form {X : Matrix ι ι ℝ} (hX : Xᵀ=X) (v w : ι → ℝ) :
    (X *ᵥ v) ⬝ᵥ w=∑ k,(herm_of_symm hX).eigenvalues k*
      ((herm_of_symm hX).eigenvectorBasis k).ofLp ⬝ᵥ v*(((herm_of_symm hX).eigenvectorBasis k).ofLp ⬝ᵥ w) := by
  set h := herm_of_symm hX
  set b := h.eigenvectorBasis
  have P := b.sum_inner_mul_inner (WithLp.toLp 2 (X *ᵥ v)) (WithLp.toLp 2 w)
  rw [euc_inner] at P
  rw [← P]
  refine sum_congr rfl fun k _ => ?_
  have e1 : inner ℝ (WithLp.toLp 2 (X *ᵥ v) : EuclideanSpace ℝ ι) (b k)=h.eigenvalues k*((b k).ofLp ⬝ᵥ v) := by
    rw [show (b k)=WithLp.toLp 2 (b k).ofLp from rfl,euc_inner,dotProduct_comm,dotProduct_mulVec,
      ← mulVec_transpose,hX,h.mulVec_eigenvectorBasis k,smul_dotProduct,smul_eq_mul]
  have e2 : inner ℝ (b k) (WithLp.toLp 2 w : EuclideanSpace ℝ ι)=(b k).ofLp ⬝ᵥ w := by
    rw [show (b k)=WithLp.toLp 2 (b k).ofLp from rfl,euc_inner]
  rw [e1,e2]

theorem eigvec_unit {X : Matrix ι ι ℝ} (hX : Xᵀ=X) (k : ι) :
    ((herm_of_symm hX).eigenvectorBasis k).ofLp ⬝ᵥ ((herm_of_symm hX).eigenvectorBasis k).ofLp=1 := by
  rw [← euc_inner]
  exact real_inner_self_eq_norm_sq _ |>.trans (by rw [((herm_of_symm hX).eigenvectorBasis.orthonormal.1 k)]; norm_num)

theorem parseval_dot {X : Matrix ι ι ℝ} (hX : Xᵀ=X) (v : ι → ℝ) :
    ∑ k,(((herm_of_symm hX).eigenvectorBasis k).ofLp ⬝ᵥ v)^2=v ⬝ᵥ v := by
  have P := (herm_of_symm hX).eigenvectorBasis.sum_inner_mul_inner (WithLp.toLp 2 v) (WithLp.toLp 2 v)
  rw [euc_inner] at P
  rw [← P]
  refine sum_congr rfl fun k _ => ?_
  rw [show ((herm_of_symm hX).eigenvectorBasis k)=WithLp.toLp 2 ((herm_of_symm hX).eigenvectorBasis k).ofLp from rfl,
    euc_inner,euc_inner,dotProduct_comm v,sq]

/-- A lower bound on all eigenvalues gives the lower quadratic form bound. -/
theorem form_lower {X : Matrix ι ι ℝ} (hX : Xᵀ=X) {ν : ℝ} (h : ∀ k,ν ≤ (herm_of_symm hX).eigenvalues k)
    (v : ι → ℝ) : ν*(v ⬝ᵥ v) ≤ (X *ᵥ v) ⬝ᵥ v := by
  rw [spectral_form hX,← parseval_dot hX,mul_sum]
  refine sum_le_sum fun k _ => ?_
  nlinarith [h k,sq_nonneg (((herm_of_symm hX).eigenvectorBasis k).ofLp ⬝ᵥ v)]

/-- A bound on all eigenvalues gives the operator bound. -/
theorem form_op {X : Matrix ι ι ℝ} (hX : Xᵀ=X) {c : ℝ} (h : ∀ k,|(herm_of_symm hX).eigenvalues k| ≤ c)
    (v : ι → ℝ) : (X *ᵥ v) ⬝ᵥ (X *ᵥ v) ≤ c^2*(v ⬝ᵥ v) := by
  rw [spectral_form hX,← parseval_dot hX,mul_sum]
  refine sum_le_sum fun k _ => ?_
  set b := ((herm_of_symm hX).eigenvectorBasis k).ofLp
  set l := (herm_of_symm hX).eigenvalues k
  have e : b ⬝ᵥ (X *ᵥ v)=l*(b ⬝ᵥ v) := by
    rw [dotProduct_mulVec,← mulVec_transpose,hX,dotProduct_comm,(herm_of_symm hX).mulVec_eigenvectorBasis k]
    simp [b,l,smul_dotProduct,dotProduct_comm]
  rw [e]
  have hl : l^2 ≤ c^2 := by
    have := h k
    exact sq_le_sq' (abs_le.mp this).1 (abs_le.mp this).2
  nlinarith [sq_nonneg (b ⬝ᵥ v)]

/-- Square roots: a lower bound `ν²` on `P²` gives `ν` on `P` for `P≥0`. -/
theorem root_lower {P : Matrix ι ι ℝ} (hP : Pᵀ=P) (hpos : ∀ k,0 ≤ (herm_of_symm hP).eigenvalues k)
    {ν : ℝ} (hν : 0<ν) (hsq : ∀ x,ν^2*(x ⬝ᵥ x) ≤ ((P*P) *ᵥ x) ⬝ᵥ x) (v : ι → ℝ) :
    ν*(v ⬝ᵥ v) ≤ (P *ᵥ v) ⬝ᵥ v := by
  apply form_lower hP
  intro k
  set u := ((herm_of_symm hP).eigenvectorBasis k).ofLp
  set l := (herm_of_symm hP).eigenvalues k
  have hu : P *ᵥ u=l • u := (herm_of_symm hP).mulVec_eigenvectorBasis k
  have h1 := hsq u
  rw [← mulVec_mulVec,hu,mulVec_smul,hu,smul_smul,smul_dotProduct,smul_eq_mul,eigvec_unit hP] at h1
  have := hpos k
  nlinarith

/-- **Operator Lipschitz bound of the square root**:
`|(P-Q)v|²≤(δ/(2ν))²|v|²`. -/
theorem root_lipschitz {P Q : Matrix ι ι ℝ} (hP : Pᵀ=P) (hQ : Qᵀ=Q) {ν δ : ℝ} (hν : 0<ν)
    (hPν : ∀ x,ν*(x ⬝ᵥ x) ≤ (P *ᵥ x) ⬝ᵥ x) (hQν : ∀ x,ν*(x ⬝ᵥ x) ≤ (Q *ᵥ x) ⬝ᵥ x)
    (hδ : ∀ x,|((P*P-Q*Q) *ᵥ x) ⬝ᵥ x| ≤ δ*(x ⬝ᵥ x)) (v : ι → ℝ) :
    ((P-Q) *ᵥ v) ⬝ᵥ ((P-Q) *ᵥ v) ≤ (δ/(2*ν))^2*(v ⬝ᵥ v) := by
  have hX : (P-Q)ᵀ=P-Q := by rw [transpose_sub,hP,hQ]
  apply form_op hX
  intro k
  set u := ((herm_of_symm hX).eigenvectorBasis k).ofLp
  set l := (herm_of_symm hX).eigenvalues k
  have hu : (P-Q) *ᵥ u=l • u := (herm_of_symm hX).mulVec_eigenvectorBasis k
  have hsplit : P*P-Q*Q=P*(P-Q)+(P-Q)*Q := by noncomm_ring
  have e : ((P*P-Q*Q) *ᵥ u) ⬝ᵥ u=l*((P *ᵥ u) ⬝ᵥ u+(Q *ᵥ u) ⬝ᵥ u) := by
    rw [hsplit,add_mulVec,← mulVec_mulVec,← mulVec_mulVec,hu,mulVec_smul,add_dotProduct,smul_dotProduct,
      smul_eq_mul]
    have : ((P-Q) *ᵥ (Q *ᵥ u)) ⬝ᵥ u=l*((Q *ᵥ u) ⬝ᵥ u) := by
      rw [dotProduct_comm,dotProduct_mulVec,← mulVec_transpose,hX,hu,smul_dotProduct,smul_eq_mul,
        dotProduct_comm]
    rw [this]; ring
  have h1 := hδ u
  rw [e,eigvec_unit hX,mul_one,abs_mul] at h1
  have hp := hPν u; have hq := hQν u
  rw [eigvec_unit hX,mul_one] at hp hq
  have hpq : 2*ν ≤ (P *ᵥ u) ⬝ᵥ u+(Q *ᵥ u) ⬝ᵥ u := by linarith
  rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ (P *ᵥ u) ⬝ᵥ u+(Q *ᵥ u) ⬝ᵥ u)] at h1
  rw [le_div_iff₀ (by positivity)]
  nlinarith [abs_nonneg l]

end

end SlabHeat3D
