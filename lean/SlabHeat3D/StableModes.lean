import SlabHeat3D.StableSkewInverse
import SlabHeat3D.GapFaceData

/-! # M3, the proof of (stable): `E` and `S=K_0^{-1}E` on the quadratic coefficients

Paper (technical.tex): "restrict the two normal angles in the exact
stiffness basis to `[θ_*,π-θ_*]` for fixed small `θ_*>0`. Denote this
restriction on opposite polarizations by `E`. Mirror oddness forces the two
normal indices to have opposite parity. The spacings and face amplitudes of
Lemma gap-face then give `‖K_0^{-1}E‖≤C_{θ_*}N`, `‖B_0K_0^{-1}E‖≤C_{θ_*}√N`."

The quadratic coefficients `Y` in energy coordinates `y=(Rq,p)` form a
Euclidean space (the Gaussian coefficient form). `E` is defined in the mode
coordinates `U^*ZU` of a real orthonormal layer basis per transverse mode: it
keeps the opposite polarizations of the pairs with equal transverse modes,
distinct normal indices and both angles in `[θ_*,π-θ_*]`. When the basis and
the angles are chosen equal at `k` and `-k`, `E` maps real coefficients to
real ones. It is an orthogonal projection commuting with `K_0Y=AᵀY+YA`, and
Lemma gap-face (on the range of `E`) gives `S=K_0^{-1}E` with
`‖S‖≤πN/(cθ_*)` and `‖B_0S‖≤2|A|π√N/(cθ_*)`, `N=n+1`. The paper's
opposite parity enters only through `j≠l`.
-/

namespace SlabHeat3D.EulerSum
open Finset Matrix
open scoped Real ComplexConjugate Matrix InnerProductSpace

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

/-! ### Euclidean coordinates -/

theorem eu_inner {ι : Type} [Fintype ι] (v w : EuclideanSpace ℝ ι) : ⟪v,w⟫_ℝ=∑ i,v i*w i := by
  simp only [PiLp.inner_apply]; exact sum_congr rfl fun i _ => mul_comm _ _

theorem eu_norm_sq {ι : Type} [Fintype ι] (v : EuclideanSpace ℝ ι) : ‖v‖^2=∑ i,v i^2 := by
  rw [EuclideanSpace.norm_eq,Real.sq_sqrt (sum_nonneg fun i _ => by positivity)]; simp

/-- A linear map of coordinates as a continuous linear map of Euclidean spaces. -/
def euMap {ι ι' : Type} [Fintype ι] [Fintype ι'] (f : (ι → ℝ) →ₗ[ℝ] (ι' → ℝ)) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι' :=
  (EuclideanSpace.equiv ι' ℝ).symm.toContinuousLinearMap.comp
    ((LinearMap.toContinuousLinearMap f).comp (EuclideanSpace.equiv ι ℝ).toContinuousLinearMap)

theorem euMap_apply {ι ι' : Type} [Fintype ι] [Fintype ι'] (f : (ι → ℝ) →ₗ[ℝ] (ι' → ℝ))
    (v : EuclideanSpace ℝ ι) (i : ι') : euMap f v i=f (fun i => v i) i := rfl

/-- A linear map of matrices on the entries. -/
def matLin {ι ι' : Type} (f : Matrix ι ι ℝ →ₗ[ℝ] Matrix ι' ι' ℝ) : (ι × ι → ℝ) →ₗ[ℝ] (ι' × ι' → ℝ) where
  toFun v p := f (Matrix.of fun i j => v (i,j)) p.1 p.2
  map_add' v w := by
    funext p
    have : (Matrix.of fun i j => (v+w) (i,j))=Matrix.of (fun i j => v (i,j))+Matrix.of fun i j => w (i,j) := rfl
    show f (Matrix.of fun i j => (v+w) (i,j)) p.1 p.2=
      f (Matrix.of fun i j => v (i,j)) p.1 p.2+f (Matrix.of fun i j => w (i,j)) p.1 p.2
    rw [this,map_add]; rfl
  map_smul' c v := by
    funext p
    have : (Matrix.of fun i j => (c • v) (i,j))=c • Matrix.of fun i j => v (i,j) := rfl
    show f (Matrix.of fun i j => (c • v) (i,j)) p.1 p.2=c • f (Matrix.of fun i j => v (i,j)) p.1 p.2
    rw [this,map_smul]; rfl

/-- The matrix of a vector of entries. -/
def toMat {ι : Type} (v : EuclideanSpace ℝ (ι × ι)) : Matrix ι ι ℝ := Matrix.of fun i j => v (i,j)

theorem toMat_inj {ι : Type} {v w : EuclideanSpace ℝ (ι × ι)} (h : toMat v=toMat w) : v=w := by
  ext p; exact congrFun (congrFun h p.1) p.2

/-- The Frobenius pairing. -/
def frob {ι : Type} [Fintype ι] (A B : Matrix ι ι ℝ) : ℝ := ∑ i,∑ j,A i j*B i j

theorem frob_comm {ι : Type} [Fintype ι] (A B : Matrix ι ι ℝ) : frob A B=frob B A := by
  simp only [frob,mul_comm]

theorem eu_inner_mat {ι : Type} [Fintype ι] (v w : EuclideanSpace ℝ (ι × ι)) :
    ⟪v,w⟫_ℝ=frob (toMat v) (toMat w) := by
  rw [eu_inner,Fintype.sum_prod_type]; rfl

theorem eu_norm_mat {ι : Type} [Fintype ι] (v : EuclideanSpace ℝ (ι × ι)) : ‖v‖^2=hsN (toMat v)^2 := by
  rw [eu_norm_sq,hsN_sq,Fintype.sum_prod_type]; rfl

/-! ### The window on site matrices -/

section window
variable {n M : ℕ} [NeZero M]

/-- The pairs kept by `E`: equal transverse modes, distinct normal indices,
both angles in `[θ_*,π-θ_*]`. -/
def winPair (θ : Face M → Fin (n+1) → ℝ) (θs : ℝ) (α β : Face M × Fin (n+1)) : Prop :=
  α.1=β.1 ∧ α.2 ≠ β.2 ∧ θs ≤ θ α.1 α.2 ∧ θ α.1 α.2 ≤ π-θs ∧ θs ≤ θ β.1 β.2 ∧ θ β.1 β.2 ≤ π-θs

open Classical in
/-- The window mask. -/
def winMask (θ : Face M → Fin (n+1) → ℝ) (θs : ℝ) (α β : Face M × Fin (n+1)) : ℝ :=
  if winPair θ θs α β then 1 else 0

omit [NeZero M] in
theorem winMask_sq (θ : Face M → Fin (n+1) → ℝ) (θs : ℝ) (α β : Face M × Fin (n+1)) :
    winMask θ θs α β*winMask θ θs α β=winMask θ θs α β := by
  unfold winMask; split_ifs <;> simp

omit [NeZero M] in
theorem winMask_neg {θ : Face M → Fin (n+1) → ℝ} (hθ : ∀ k,θ (-k)=θ k) (θs : ℝ) (α β : Face M × Fin (n+1)) :
    winMask θ θs (-α.1,α.2) (-β.1,β.2)=winMask θ θs α β := by
  have e : winPair θ θs (-α.1,α.2) (-β.1,β.2) ↔ winPair θ θs α β := by
    simp only [winPair,neg_inj,hθ]
  unfold winMask
  by_cases w : winPair θ θs α β
  · rw [if_pos (e.2 w),if_pos w]
  · rw [if_neg (fun q => w (e.1 q)),if_neg w]

/-- The masked mode coefficients. -/
def winCoef (φ : Face M → Fin (n+1) → Fin (n+1) → ℝ) (θ : Face M → Fin (n+1) → ℝ) (θs : ℝ)
    (Z : Matrix (Site n M) (Site n M) ℝ) : Matrix (Face M × Fin (n+1)) (Face M × Fin (n+1)) ℂ :=
  fun α β => (winMask θ θs α β:ℂ)*modeCoef φ Z α β

/-- `M⁻⁴U(mask⊙U^*ZU)U^*`. -/
def winC (φ : Face M → Fin (n+1) → Fin (n+1) → ℝ) (θ : Face M → Fin (n+1) → ℝ) (θs : ℝ)
    (Z : Matrix (Site n M) (Site n M) ℝ) : Matrix (Site n M) (Site n M) ℂ :=
  ((M:ℂ)^4)⁻¹ • (modeU φ*winCoef φ θ θs Z*(modeU φ)ᴴ)

/-- The window restriction of a site matrix. -/
def winSite (φ : Face M → Fin (n+1) → Fin (n+1) → ℝ) (θ : Face M → Fin (n+1) → ℝ) (θs : ℝ)
    (Z : Matrix (Site n M) (Site n M) ℝ) : Matrix (Site n M) (Site n M) ℝ :=
  Matrix.of fun s t => (winC φ θ θs Z s t).re

theorem modeCoef_smul (φ : Face M → Fin (n+1) → Fin (n+1) → ℝ) (c : ℝ) (Z : Matrix (Site n M) (Site n M) ℝ) :
    modeCoef φ (c • Z)=(c:ℂ) • modeCoef φ Z := by
  have : complexStiffness (c • Z)=(c:ℂ) • complexStiffness Z := by
    ext i j; simp [complexStiffness]
  simp only [modeCoef,this,Matrix.mul_smul,Matrix.smul_mul]

theorem winSite_add (φ : Face M → Fin (n+1) → Fin (n+1) → ℝ) (θ : Face M → Fin (n+1) → ℝ) (θs : ℝ)
    (Z Z' : Matrix (Site n M) (Site n M) ℝ) : winSite φ θ θs (Z+Z')=winSite φ θ θs Z+winSite φ θ θs Z' := by
  have : winCoef φ θ θs (Z+Z')=winCoef φ θ θs Z+winCoef φ θ θs Z' := by
    ext α β; simp only [winCoef,modeCoef_add,Matrix.add_apply,mul_add]
  ext s t
  simp only [winSite,winC,this,Matrix.mul_add,Matrix.add_mul,smul_add,Matrix.add_apply,Matrix.of_apply,
    Complex.add_re]

theorem winSite_smul (φ : Face M → Fin (n+1) → Fin (n+1) → ℝ) (θ : Face M → Fin (n+1) → ℝ) (θs : ℝ)
    (c : ℝ) (Z : Matrix (Site n M) (Site n M) ℝ) : winSite φ θ θs (c • Z)=c • winSite φ θ θs Z := by
  have : winCoef φ θ θs (c • Z)=(c:ℂ) • winCoef φ θ θs Z := by
    ext α β; simp only [winCoef,modeCoef_smul,Matrix.smul_apply,smul_eq_mul]; ring
  ext s t
  simp only [winSite,winC,this,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply,Matrix.of_apply,
    smul_eq_mul]
  rw [mul_left_comm,Complex.re_ofReal_mul]

/-! ### Realness -/

theorem modeU_conj {φ : Face M → Fin (n+1) → Fin (n+1) → ℝ} (hφ : ∀ k,φ (-k)=φ k) (s : Site n M)
    (α : Face M × Fin (n+1)) : star (modeU φ s α)=modeU φ s (-α.1,α.2) := by
  simp only [modeU,modeVec,star_mul',Complex.star_def,Complex.conj_ofReal,hφ]
  congr 1
  rw [modeChar_comm (-α.1),Bonded.modeChar_neg_conj,modeChar_comm]

theorem modeCoef_sum (φ : Face M → Fin (n+1) → Fin (n+1) → ℝ) (Z : Matrix (Site n M) (Site n M) ℝ)
    (α β : Face M × Fin (n+1)) :
    modeCoef φ Z α β=∑ s,∑ t,star (modeU φ s α)*(Z s t:ℂ)*modeU φ t β := by
  simp only [modeCoef,Matrix.mul_apply,conjTranspose_apply,complexStiffness,map_apply,
    Complex.ofRealHom_eq_coe,Finset.sum_mul]
  exact Finset.sum_comm

theorem modeCoef_conj {φ : Face M → Fin (n+1) → Fin (n+1) → ℝ} (hφ : ∀ k,φ (-k)=φ k)
    (Z : Matrix (Site n M) (Site n M) ℝ) (α β : Face M × Fin (n+1)) :
    star (modeCoef φ Z α β)=modeCoef φ Z (-α.1,α.2) (-β.1,β.2) := by
  have hU (s : Site n M) : modeU φ s α=star (modeU φ s (-α.1,α.2)) := by
    rw [modeU_conj hφ]; simp
  rw [modeCoef_sum,modeCoef_sum,star_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [star_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [star_mul',star_mul',star_star,modeU_conj hφ,hU s]
  simp only [Complex.star_def,Complex.conj_ofReal]

/-- The mode reflection `(k,j) ↦ (-k,j)`. -/
def modeNeg : (Face M × Fin (n+1)) ≃ (Face M × Fin (n+1)) :=
  Equiv.prodCongr (Equiv.neg (Face M)) (Equiv.refl _)

omit [NeZero M] in
theorem modeNeg_apply (α : Face M × Fin (n+1)) : modeNeg α=(-α.1,α.2) := rfl

theorem winC_real {φ : Face M → Fin (n+1) → Fin (n+1) → ℝ} (hφ : ∀ k,φ (-k)=φ k)
    {θ : Face M → Fin (n+1) → ℝ} (hθ : ∀ k,θ (-k)=θ k) (θs : ℝ) (Z : Matrix (Site n M) (Site n M) ℝ)
    (s t : Site n M) : star (winC φ θ θs Z s t)=winC φ θ θs Z s t := by
  have hW (α β : Face M × Fin (n+1)) :
      star (winCoef φ θ θs Z α β)=winCoef φ θ θs Z (-α.1,α.2) (-β.1,β.2) := by
    simp only [winCoef,star_mul',← modeCoef_conj hφ,winMask_neg hθ,Complex.star_def,Complex.conj_ofReal]
  have hU (s : Site n M) (α : Face M × Fin (n+1)) : modeU φ s α=star (modeU φ s (-α.1,α.2)) := by
    rw [modeU_conj hφ]; simp
  have e : winC φ θ θs Z s t=((M:ℂ)^4)⁻¹*∑ α,∑ β,modeU φ s α*winCoef φ θ θs Z α β*star (modeU φ t β) := by
    simp only [winC,Matrix.smul_apply,Matrix.mul_apply,conjTranspose_apply,smul_eq_mul,Finset.sum_mul]
    rw [Finset.sum_comm]
  have c : star (((M:ℂ)^4)⁻¹)=((M:ℂ)^4)⁻¹ := by simp
  rw [e,star_mul',c,star_sum]
  congr 1
  refine Fintype.sum_equiv modeNeg _ _ fun α => ?_
  rw [star_sum]
  refine Fintype.sum_equiv modeNeg _ _ fun β => ?_
  rw [star_mul',star_mul',star_star,hW,modeU_conj hφ,hU t β,modeNeg_apply,modeNeg_apply]

theorem cstiff_winSite {φ : Face M → Fin (n+1) → Fin (n+1) → ℝ} (hφ : ∀ k,φ (-k)=φ k)
    {θ : Face M → Fin (n+1) → ℝ} (hθ : ∀ k,θ (-k)=θ k) (θs : ℝ) (Z : Matrix (Site n M) (Site n M) ℝ) :
    complexStiffness (winSite φ θ θs Z)=winC φ θ θs Z := by
  ext s t
  simp only [complexStiffness,map_apply,Complex.ofRealHom_eq_coe,winSite,Matrix.of_apply]
  exact Complex.conj_eq_iff_re.mp (by rw [← Complex.star_def]; exact winC_real hφ hθ θs Z s t)

/-! ### The window in the mode coordinates -/

theorem modeU_unitary {φ : Face M → Fin (n+1) → Fin (n+1) → ℝ}
    (h : ∀ k j l,∑ i,φ k j i*φ k l i=if j=l then 1 else 0) :
    (modeU φ)ᴴ*modeU φ=((M:ℂ)^2) • (1 : Matrix (Face M × Fin (n+1)) (Face M × Fin (n+1)) ℂ) := by
  have M0 : (M:ℂ)^2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast NeZero.ne M)
  have h1 : (((M:ℂ)^2)⁻¹ • modeU φ)*(modeU φ)ᴴ=1 := by
    rw [Matrix.smul_mul,modeU_complete h,smul_smul,inv_mul_cancel₀ M0,one_smul]
  have h2 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.prodComm (Fin (n+1)) (Face M))).mp h1
  rw [Matrix.mul_smul] at h2
  calc (modeU φ)ᴴ*modeU φ=((M:ℂ)^2) • (((M:ℂ)^2)⁻¹ • ((modeU φ)ᴴ*modeU φ)) := by
        rw [smul_smul,mul_inv_cancel₀ M0,one_smul]
    _ = _ := by rw [h2]

/-- **The window acts on the mode coefficients by the mask.** -/
theorem modeCoef_winSite {φ : Face M → Fin (n+1) → Fin (n+1) → ℝ}
    (h : ∀ k j l,∑ i,φ k j i*φ k l i=if j=l then 1 else 0) (hφ : ∀ k,φ (-k)=φ k)
    {θ : Face M → Fin (n+1) → ℝ} (hθ : ∀ k,θ (-k)=θ k) (θs : ℝ) (Z : Matrix (Site n M) (Site n M) ℝ) :
    modeCoef φ (winSite φ θ θs Z)=winCoef φ θ θs Z := by
  have M0 : (M:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  have hu := modeU_unitary h
  calc modeCoef φ (winSite φ θ θs Z)=((M:ℂ)^4)⁻¹ •
        (((modeU φ)ᴴ*modeU φ)*winCoef φ θ θs Z*((modeU φ)ᴴ*modeU φ)) := by
        rw [modeCoef,cstiff_winSite hφ hθ,winC]
        simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc]
    _ = winCoef φ θ θs Z := by
        have e : ((M:ℂ)^4)⁻¹*(M:ℂ)^2*(M:ℂ)^2=1 := by field_simp; try ring
        rw [hu,Matrix.smul_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,Matrix.mul_one,smul_smul,
          smul_smul,e,one_smul]

theorem modeCoef_inj {φ : Face M → Fin (n+1) → Fin (n+1) → ℝ}
    (h : ∀ k j l,∑ i,φ k j i*φ k l i=if j=l then 1 else 0) {Z Z' : Matrix (Site n M) (Site n M) ℝ}
    (e : modeCoef φ Z=modeCoef φ Z') : Z=Z' := by
  have p := mode_parseval h (Z-Z')
  rw [modeCoef_sub,e,sub_self] at p
  simp only [Matrix.zero_apply,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    sum_const_zero] at p
  have M4 : (0:ℝ)<(M:ℝ)^4 := by
    have : (0:ℝ)<M := by exact_mod_cast NeZero.pos M
    positivity
  have z : ∑ s,∑ t,(Z-Z') s t^2=0 := by
    rcases mul_eq_zero.mp p.symm with q|q
    · exact absurd q M4.ne'
    · exact q
  ext s t
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => sum_nonneg fun t _ => sq_nonneg _)).mp z s (mem_univ _)
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => sq_nonneg _)).mp this t (mem_univ _)
  have := pow_eq_zero_iff (n:=2) (by norm_num) |>.mp this
  rw [Matrix.sub_apply,sub_eq_zero] at this
  exact this

/-- **Polarized Parseval.** -/
theorem frob_polar {φ : Face M → Fin (n+1) → Fin (n+1) → ℝ}
    (h : ∀ k j l,∑ i,φ k j i*φ k l i=if j=l then 1 else 0) (Z Z' : Matrix (Site n M) (Site n M) ℝ) :
    (M:ℝ)^4*frob Z Z'=∑ α,∑ β,(star (modeCoef φ Z α β)*modeCoef φ Z' α β).re := by
  have p1 := mode_parseval h (Z+Z')
  have p2 := mode_parseval h (Z-Z')
  rw [modeCoef_add] at p1
  rw [modeCoef_sub] at p2
  have l (a b : ℂ) : (star a*b).re=(‖a+b‖^2-‖a-b‖^2)/4 := by
    rw [norm_sq_reim,norm_sq_reim]
    simp only [Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im,Complex.add_re,
      Complex.add_im,Complex.sub_re,Complex.sub_im]
    ring
  have r (x y : ℝ) : x*y=((x+y)^2-(x-y)^2)/4 := by ring
  simp only [l,frob,r,Matrix.add_apply,Matrix.sub_apply] at p1 p2 ⊢
  simp only [← Finset.sum_div,Finset.sum_sub_distrib,p1,p2]
  ring

/-- **The window is symmetric.** -/
theorem winSite_symm {φ : Face M → Fin (n+1) → Fin (n+1) → ℝ}
    (h : ∀ k j l,∑ i,φ k j i*φ k l i=if j=l then 1 else 0) (hφ : ∀ k,φ (-k)=φ k)
    {θ : Face M → Fin (n+1) → ℝ} (hθ : ∀ k,θ (-k)=θ k) (θs : ℝ) (Z Z' : Matrix (Site n M) (Site n M) ℝ) :
    frob (winSite φ θ θs Z) Z'=frob Z (winSite φ θ θs Z') := by
  have M4 : (0:ℝ)<(M:ℝ)^4 := by
    have : (0:ℝ)<M := by exact_mod_cast NeZero.pos M
    positivity
  refine mul_left_cancel₀ M4.ne' ?_
  rw [frob_polar h,frob_polar h,modeCoef_winSite h hφ hθ,modeCoef_winSite h hφ hθ]
  refine sum_congr rfl fun α _ => sum_congr rfl fun β _ => ?_
  simp only [winCoef,star_mul',Complex.star_def,Complex.conj_ofReal]
  rw [mul_assoc,Complex.re_ofReal_mul,mul_left_comm,Complex.re_ofReal_mul]

/-- **The window is idempotent.** -/
theorem winSite_idem {φ : Face M → Fin (n+1) → Fin (n+1) → ℝ}
    (h : ∀ k j l,∑ i,φ k j i*φ k l i=if j=l then 1 else 0) (hφ : ∀ k,φ (-k)=φ k)
    {θ : Face M → Fin (n+1) → ℝ} (hθ : ∀ k,θ (-k)=θ k) (θs : ℝ) (Z : Matrix (Site n M) (Site n M) ℝ) :
    winSite φ θ θs (winSite φ θ θs Z)=winSite φ θ θs Z := by
  refine modeCoef_inj h ?_
  rw [modeCoef_winSite h hφ hθ,modeCoef_winSite h hφ hθ]
  ext α β
  simp only [winCoef,modeCoef_winSite h hφ hθ,← mul_assoc,← Complex.ofReal_mul,winMask_sq]

end window

/-! ### `E` on the quadratic coefficients -/

section opp
variable {n M : ℕ} [NeZero M]

/-- **`E`**: the window on the opposite polarizations,
`[[W S,W R],[-W R,W S]]` with `S=(Y₁₁+Y₂₂)/2`, `R=(Y₁₂-Y₂₁)/2`. -/
def winE (φ : Face M → Fin (n+1) → Fin (n+1) → ℝ) (θ : Face M → Fin (n+1) → ℝ) (θs : ℝ)
    (Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) :
    Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ :=
  fromBlocks (winSite φ θ θs (symPart Y)) (winSite φ θ θs (rotPart Y)) (-winSite φ θ θs (rotPart Y))
    (winSite φ θ θs (symPart Y))

/-- The opposite-polarization part of a complex `2×2` block. -/
def oppC (X : Fin 2 → Fin 2 → ℂ) : Fin 2 → Fin 2 → ℂ :=
  ![![(X 0 0+X 1 1)/2,(X 0 1-X 1 0)/2],![-((X 0 1-X 1 0)/2),(X 0 0+X 1 1)/2]]

omit [NeZero M] in
theorem toBlocks_pick (Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) :
    Y.toBlocks₁₁=pickBlock Y 0 0 ∧ Y.toBlocks₁₂=pickBlock Y 0 1 ∧ Y.toBlocks₂₁=pickBlock Y 1 0 ∧
      Y.toBlocks₂₂=pickBlock Y 1 1 := ⟨rfl,rfl,rfl,rfl⟩

omit [NeZero M] in
theorem pick_fromBlocks (A B C D : Matrix (Site n M) (Site n M) ℝ) :
    pickBlock (fromBlocks A B C D) 0 0=A ∧ pickBlock (fromBlocks A B C D) 0 1=B ∧
      pickBlock (fromBlocks A B C D) 1 0=C ∧ pickBlock (fromBlocks A B C D) 1 1=D := ⟨rfl,rfl,rfl,rfl⟩

/-- **`E` in the mode coordinates**: the mask times the opposite part. -/
theorem blockCoef_winE {φ : Face M → Fin (n+1) → Fin (n+1) → ℝ}
    (h : ∀ k j l,∑ i,φ k j i*φ k l i=if j=l then 1 else 0) (hφ : ∀ k,φ (-k)=φ k)
    {θ : Face M → Fin (n+1) → ℝ} (hθ : ∀ k,θ (-k)=θ k) (θs : ℝ)
    (Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) (α β : Face M × Fin (n+1)) :
    blockCoef φ (winE φ θ θs Y) α β=(winMask θ θs α β:ℂ) • oppC (blockCoef φ Y α β) := by
  set m : ℂ := (winMask θ θs α β:ℂ)
  have W (Z : Matrix (Site n M) (Site n M) ℝ) : modeCoef φ (winSite φ θ θs Z) α β=m*modeCoef φ Z α β := by
    rw [modeCoef_winSite h hφ hθ]; rfl
  have e00 : blockCoef φ (winE φ θ θs Y) α β 0 0=m*modeCoef φ (symPart Y) α β := W _
  have e01 : blockCoef φ (winE φ θ θs Y) α β 0 1=m*modeCoef φ (rotPart Y) α β := W _
  have e10 : blockCoef φ (winE φ θ θs Y) α β 1 0=-(m*modeCoef φ (rotPart Y) α β) := by
    show modeCoef φ (-winSite φ θ θs (rotPart Y)) α β=_
    rw [modeCoef_neg,Matrix.neg_apply,W]
  have e11 : blockCoef φ (winE φ θ θs Y) α β 1 1=m*modeCoef φ (symPart Y) α β := W _
  have s : modeCoef φ (symPart Y) α β=(blockCoef φ Y α β 0 0+blockCoef φ Y α β 1 1)/2 := by
    show modeCoef φ ((2:ℝ)⁻¹ • (pickBlock Y 0 0+pickBlock Y 1 1)) α β=_
    rw [modeCoef_smul,modeCoef_add,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
    simp only [blockCoef]; push_cast; ring
  have r : modeCoef φ (rotPart Y) α β=(blockCoef φ Y α β 0 1-blockCoef φ Y α β 1 0)/2 := by
    show modeCoef φ ((2:ℝ)⁻¹ • (pickBlock Y 0 1-pickBlock Y 1 0)) α β=_
    rw [modeCoef_smul,modeCoef_sub,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul]
    simp only [blockCoef]; push_cast; ring
  ext a b
  fin_cases a <;> fin_cases b
  · simp only [Fin.zero_eta,Fin.isValue,e00,s,Pi.smul_apply,smul_eq_mul,oppC,Matrix.cons_val_zero]
  · simp only [Fin.zero_eta,Fin.isValue,Fin.mk_one,e01,r,Pi.smul_apply,smul_eq_mul,oppC,Matrix.cons_val_zero,
      Matrix.cons_val_one]
  · simp only [Fin.zero_eta,Fin.isValue,Fin.mk_one,e10,r,Pi.smul_apply,smul_eq_mul,oppC,Matrix.cons_val_zero,
      Matrix.cons_val_one]; ring
  · simp only [Fin.isValue,Fin.mk_one,e11,s,Pi.smul_apply,smul_eq_mul,oppC,Matrix.cons_val_zero,
      Matrix.cons_val_one]

theorem blockCoef_inj {φ : Face M → Fin (n+1) → Fin (n+1) → ℝ}
    (h : ∀ k j l,∑ i,φ k j i*φ k l i=if j=l then 1 else 0)
    {Y Y' : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ}
    (e : ∀ α β,blockCoef φ Y α β=blockCoef φ Y' α β) : Y=Y' := by
  have p := block_parseval h (Y-Y')
  have z (α β : Face M × Fin (n+1)) (a b : Fin 2) : blockCoef φ (Y-Y') α β a b=0 := by
    have : pickBlock (Y-Y') a b=pickBlock Y a b-pickBlock Y' a b := rfl
    simp only [blockCoef,this,modeCoef_sub,Matrix.sub_apply]
    rw [sub_eq_zero]; exact congrFun (congrFun (e α β) a) b
  simp only [z,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sum_const_zero] at p
  have M4 : (0:ℝ)<(M:ℝ)^4 := by
    have : (0:ℝ)<M := by exact_mod_cast NeZero.pos M
    positivity
  have z2 : hsN (Y-Y')^2=0 := by
    rcases mul_eq_zero.mp p with q|q
    · exact absurd q M4.ne'
    · exact q
  rw [hsN_sq] at z2
  ext i j
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => sum_nonneg fun t _ => sq_nonneg _)).mp z2 i (mem_univ _)
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => sq_nonneg _)).mp this j (mem_univ _)
  have := pow_eq_zero_iff (n:=2) (by norm_num) |>.mp this
  rw [Matrix.sub_apply,sub_eq_zero] at this
  exact this

theorem liouBlockC_oppC (a b : ℝ) (m : ℂ) (X : Fin 2 → Fin 2 → ℂ) :
    liouBlockC a b (m • oppC X)=m • oppC (liouBlockC a b X) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [liouBlockC,oppC] <;> ring

/-- **`E` commutes with `K_0`.** -/
theorem liouv_winE {φ : Face M → Fin (n+1) → Fin (n+1) → ℝ}
    (h : ∀ k j l,∑ i,φ k j i*φ k l i=if j=l then 1 else 0) (hφ : ∀ k,φ (-k)=φ k)
    {R : Matrix (Site n M) (Site n M) ℝ} (hR : Rᵀ=R) {ω : Face M × Fin (n+1) → ℝ}
    (eig : ∀ α : Face M × Fin (n+1),complexStiffness R *ᵥ modeVec (φ α.1 α.2) α.1=(ω α:ℂ) • modeVec (φ α.1 α.2) α.1)
    {θ : Face M → Fin (n+1) → ℝ} (hθ : ∀ k,θ (-k)=θ k) (θs : ℝ)
    (Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) :
    liouv R (winE φ θ θs Y)=winE φ θ θs (liouv R Y) := by
  refine blockCoef_inj h fun α β => ?_
  rw [liouv_block hR eig,blockCoef_winE h hφ hθ,blockCoef_winE h hφ hθ,liouv_block hR eig,liouBlockC_oppC]

theorem symPart_winE (φ : Face M → Fin (n+1) → Fin (n+1) → ℝ) (θ : Face M → Fin (n+1) → ℝ) (θs : ℝ)
    (Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) :
    symPart (winE φ θ θs Y)=winSite φ θ θs (symPart Y) ∧ rotPart (winE φ θ θs Y)=winSite φ θ θs (rotPart Y) := by
  constructor
  · simp only [symPart,winE,toBlocks_fromBlocks₁₁,toBlocks_fromBlocks₂₂,← two_smul ℝ,smul_smul]; norm_num
  · simp only [rotPart,winE,toBlocks_fromBlocks₁₂,toBlocks_fromBlocks₂₁,sub_neg_eq_add,← two_smul ℝ,smul_smul]
    norm_num

/-- **`E` is idempotent.** -/
theorem winE_idem {φ : Face M → Fin (n+1) → Fin (n+1) → ℝ}
    (h : ∀ k j l,∑ i,φ k j i*φ k l i=if j=l then 1 else 0) (hφ : ∀ k,φ (-k)=φ k)
    {θ : Face M → Fin (n+1) → ℝ} (hθ : ∀ k,θ (-k)=θ k) (θs : ℝ)
    (Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) :
    winE φ θ θs (winE φ θ θs Y)=winE φ θ θs Y := by
  obtain ⟨s,r⟩ := symPart_winE φ θ θs Y
  conv_lhs => rw [winE,s,r,winSite_idem h hφ hθ,winSite_idem h hφ hθ]
  rfl

theorem frob_winE (φ : Face M → Fin (n+1) → Fin (n+1) → ℝ) (θ : Face M → Fin (n+1) → ℝ) (θs : ℝ)
    (Y Y' : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) :
    frob (winE φ θ θs Y) Y'=2*frob (winSite φ θ θs (symPart Y)) (symPart Y')+
      2*frob (winSite φ θ θs (rotPart Y)) (rotPart Y') := by
  rw [show symPart Y'=(2:ℝ)⁻¹ • (Y'.toBlocks₁₁+Y'.toBlocks₂₂) from rfl,
    show rotPart Y'=(2:ℝ)⁻¹ • (Y'.toBlocks₁₂-Y'.toBlocks₂₁) from rfl]
  simp only [frob,Fintype.sum_sum_type,winE,fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,
    fromBlocks_apply₂₂,Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,
    Matrix.neg_apply,toBlocks₁₁,toBlocks₁₂,toBlocks₂₁,toBlocks₂₂,Matrix.of_apply,smul_eq_mul,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => by ring

/-- **`E` is symmetric.** -/
theorem winE_symm {φ : Face M → Fin (n+1) → Fin (n+1) → ℝ}
    (h : ∀ k j l,∑ i,φ k j i*φ k l i=if j=l then 1 else 0) (hφ : ∀ k,φ (-k)=φ k)
    {θ : Face M → Fin (n+1) → ℝ} (hθ : ∀ k,θ (-k)=θ k) (θs : ℝ)
    (Y Y' : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) :
    frob (winE φ θ θs Y) Y'=frob Y (winE φ θ θs Y') := by
  rw [frob_comm Y,frob_winE,frob_winE,winSite_symm h hφ hθ,winSite_symm h hφ hθ θs (rotPart Y),
    frob_comm (symPart Y),frob_comm (rotPart Y)]

/-- `E` vanishes off its pairs. -/
theorem blockCoef_winE_off {φ : Face M → Fin (n+1) → Fin (n+1) → ℝ}
    (h : ∀ k j l,∑ i,φ k j i*φ k l i=if j=l then 1 else 0) (hφ : ∀ k,φ (-k)=φ k)
    {θ : Face M → Fin (n+1) → ℝ} (hθ : ∀ k,θ (-k)=θ k) (θs : ℝ)
    (Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) {α β : Face M × Fin (n+1)}
    (w : ¬winPair θ θs α β) : blockCoef φ (winE φ θ θs Y) α β=0 := by
  classical
  rw [blockCoef_winE h hφ hθ]
  simp [winMask,w]

theorem frob_trace {ι : Type} [Fintype ι] (A B : Matrix ι ι ℝ) : frob A B=trace (Aᵀ*B) := by
  simp only [frob,trace,diag_apply,Matrix.mul_apply,transpose_apply]
  exact Finset.sum_comm

theorem trace_skew_sym {ι : Type} [Fintype ι] {G P : Matrix ι ι ℝ} (hG : Gᵀ=-G) (hP : Pᵀ=P) :
    trace (G*P)=0 := by
  have t := trace_transpose (G*P)
  rw [transpose_mul,hG,hP,Matrix.mul_neg,trace_neg,trace_mul_comm] at t
  linarith

/-- **`K_0` is skew** in the Gaussian coefficient form. -/
theorem liouv_skew {R : Matrix (Site n M) (Site n M) ℝ} (hR : Rᵀ=R)
    (Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) : frob Y (liouv R Y)=0 := by
  set G := flowGen R
  have hG : Gᵀ=-G := by
    simp only [G,flowGen,fromBlocks_transpose,transpose_zero,transpose_neg,hR,fromBlocks_neg,neg_zero,neg_neg]
  have a1 : frob Y (Gᵀ*Y)=0 := by
    rw [frob_trace,trace_mul_comm,Matrix.mul_assoc,hG,Matrix.neg_mul,trace_neg,
      trace_skew_sym hG (by rw [transpose_mul,transpose_transpose]),neg_zero]
  have a2 : frob Y (Y*G)=0 := by
    rw [frob_trace,← Matrix.mul_assoc,trace_mul_comm,
      trace_skew_sym hG (by rw [transpose_mul,transpose_transpose])]
  have lin : frob Y (liouv R Y)=frob Y (Gᵀ*Y)+frob Y (Y*G) := by
    simp only [frob,liouv,Matrix.add_apply,mul_add,Finset.sum_add_distrib,G]
  rw [lin,a1,a2,add_zero]

end opp

/-! ### The operators on the quadratic coefficients -/

section ops
variable {n M : ℕ} [NeZero M]

/-- The quadratic coefficients with the Gaussian coefficient form. -/
abbrev QSpace (n M : ℕ) := EuclideanSpace ℝ (SlabCoord (Site n M) × SlabCoord (Site n M))

/-- `K_0` as a linear map. -/
def liouvLin (R : Matrix (Site n M) (Site n M) ℝ) :
    Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ →ₗ[ℝ]
      Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ where
  toFun := liouv R
  map_add' Y Y' := by simp only [liouv,Matrix.mul_add,Matrix.add_mul]; abel
  map_smul' c Y := by simp only [liouv,Matrix.mul_smul,Matrix.smul_mul,smul_add,RingHom.id_apply]

/-- `E` as a linear map. -/
def winELin (φ : Face M → Fin (n+1) → Fin (n+1) → ℝ) (θ : Face M → Fin (n+1) → ℝ) (θs : ℝ) :
    Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ →ₗ[ℝ]
      Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ where
  toFun := winE φ θ θs
  map_add' Y Y' := by
    have s : symPart (Y+Y')=symPart Y+symPart Y' := by
      ext i j; simp [symPart,toBlocks₁₁,toBlocks₂₂]; ring
    have r : rotPart (Y+Y')=rotPart Y+rotPart Y' := by
      ext i j; simp [rotPart,toBlocks₁₂,toBlocks₂₁]; ring
    simp only [winE,s,r,winSite_add,fromBlocks_add,neg_add]
  map_smul' c Y := by
    have s : symPart (c • Y)=c • symPart Y := by
      ext i j; simp [symPart,toBlocks₁₁,toBlocks₂₂]; ring
    have r : rotPart (c • Y)=c • rotPart Y := by
      ext i j; simp [rotPart,toBlocks₁₂,toBlocks₂₁]; ring
    simp only [winE,s,r,winSite_smul,fromBlocks_smul,smul_neg,RingHom.id_apply]

/-- The face momentum rows. -/
def faceLin : (SlabCoord (Site n M) × SlabCoord (Site n M) → ℝ) →ₗ[ℝ]
    (Fin 2 × Face M × SlabCoord (Site n M) → ℝ) where
  toFun v p := v (Sum.inr (faceLayer n p.1,p.2.1),p.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `K_0` on the quadratic coefficients. -/
def kMap (R : Matrix (Site n M) (Site n M) ℝ) : QSpace n M →L[ℝ] QSpace n M := euMap (matLin (liouvLin R))
/-- `E` on the quadratic coefficients. -/
def eMap (φ : Face M → Fin (n+1) → Fin (n+1) → ℝ) (θ : Face M → Fin (n+1) → ℝ) (θs : ℝ) :
    QSpace n M →L[ℝ] QSpace n M := euMap (matLin (winELin φ θ θs))
/-- `B_0`: the face momentum rows. -/
def bMap : QSpace n M →L[ℝ] EuclideanSpace ℝ (Fin 2 × Face M × SlabCoord (Site n M)) := euMap faceLin

theorem bMap_norm (v : QSpace n M) : ‖bMap v‖^2=faceSq (toMat v) := by
  rw [eu_norm_sq]
  simp only [Fintype.sum_prod_type,Fin.sum_univ_two,bMap,euMap_apply,faceLin,LinearMap.coe_mk,AddHom.coe_mk,
    faceSq,Finset.sum_add_distrib,toMat,Matrix.of_apply,faceLayer,Matrix.cons_val_zero,Matrix.cons_val_one,
    left,right]

/-- **`S=K_0^{-1}E`**: the stable bounds of Lemma gap-face on the quadratic
coefficients, `‖S‖≤πN/(cθ_*)`, `‖B_0S‖≤2|A|π√N/(cθ_*)`, `N=n+1`. -/
theorem stable_window {φ : Face M → Fin (n+1) → Fin (n+1) → ℝ}
    (h : ∀ k j l,∑ i,φ k j i*φ k l i=if j=l then 1 else 0) (hφ : ∀ k,φ (-k)=φ k)
    {R : Matrix (Site n M) (Site n M) ℝ} (hR : Rᵀ=R) {ω : Face M × Fin (n+1) → ℝ}
    (eig : ∀ α : Face M × Fin (n+1),complexStiffness R *ᵥ modeVec (φ α.1 α.2) α.1=(ω α:ℂ) • modeVec (φ α.1 α.2) α.1)
    {θ : Face M → Fin (n+1) → ℝ} (hθ : ∀ k,θ (-k)=θ k) {c A θs : ℝ} (hc : 0<c) (hθs : 0<θs) (hω : ∀ α,0 ≤ ω α)
    (gapc : ∀ k (j l : Fin (n+1)),c*(abs (((j:ℕ):ℝ)-(l:ℕ))*min (((j:ℕ):ℝ)+(l:ℕ)+2) (2*((n+1:ℕ):ℝ)-(j:ℕ)-(l:ℕ)))/
      ((n+1:ℕ):ℝ)^2 ≤ abs (ω (k,j)-ω (k,l)))
    (up : ∀ k (j : Fin (n+1)),θ k j ≤ (((j:ℕ):ℝ)+1)*π/((n+1:ℕ):ℝ))
    (upπ : ∀ k (j : Fin (n+1)),π-θ k j ≤ 2*(((n+1:ℕ):ℝ)-(j:ℕ))*π/((n+1:ℕ):ℝ))
    (amp : ∀ k j,φ k j 0^2+φ k j (Fin.last n)^2 ≤ A^2/((n+1:ℕ):ℝ)) :
    ∃ S : QSpace n M →L[ℝ] QSpace n M,
      S.comp (kMap R)=eMap φ θ θs ∧ S.comp (eMap φ θ θs)=S ∧ ContinuousLinearMap.adjoint S=-S ∧
      ‖S‖ ≤ π*((n+1:ℕ):ℝ)/(c*θs) ∧ ‖bMap.comp S‖ ≤ 2*abs A*π*Real.sqrt ((n+1:ℕ):ℝ)/(c*θs) := by
  have Np : (0:ℝ)<((n+1:ℕ):ℝ) := by positivity
  have pp := Real.pi_pos
  have gf (v : QSpace n M) := gap_face_modes h hR eig hc hθs hω gapc up upπ amp (winE φ θ θs (toMat v))
    fun α β w => blockCoef_winE_off h hφ hθ θs (toMat v) w
  have hEv (v : QSpace n M) : toMat (eMap φ θ θs v)=winE φ θ θs (toMat v) := rfl
  have hKv (v : QSpace n M) : toMat (kMap R v)=liouv R (toMat v) := rfl
  refine skew_inverse_window bMap (K:=kMap R) (E:=eMap φ θ θs) (fun v => ?_) ?_ (fun v w => ?_) ?_
    (fun v => ?_) (fun v => ?_) (by positivity) (by positivity)
  · rw [eu_inner_mat,hKv]; exact liouv_skew hR _
  · ext1 v; refine toMat_inj ?_
    show toMat (eMap φ θ θs (eMap φ θ θs v))=toMat (eMap φ θ θs v)
    rw [hEv,hEv,winE_idem h hφ hθ]
  · rw [eu_inner_mat,eu_inner_mat,hEv,hEv]; exact winE_symm h hφ hθ θs _ _
  · ext1 v; refine toMat_inj ?_
    show toMat (kMap R (eMap φ θ θs v))=toMat (eMap φ θ θs (kMap R v))
    rw [hKv,hEv,hEv,hKv,liouv_winE h hφ hR eig hθ]
  · have q := (gf v).1
    rw [← hEv,← hKv,← eu_norm_mat,← eu_norm_mat,← mul_pow] at q
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp q
  · have q := (gf v).2
    rw [← hEv,← hKv,← eu_norm_mat,← bMap_norm] at q
    have e : (2*abs A*π*Real.sqrt ((n+1:ℕ):ℝ)/(c*θs))^2=4*A^2*π^2*((n+1:ℕ):ℝ)/(c*θs)^2 := by
      rw [div_pow,mul_pow,mul_pow,mul_pow,sq_abs,Real.sq_sqrt Np.le]; ring
    have q' : ‖bMap (eMap φ θ θs v)‖^2 ≤
        (2*abs A*π*Real.sqrt ((n+1:ℕ):ℝ)/(c*θs)*‖kMap R (eMap φ θ θs v)‖)^2 := by
      rw [mul_pow,e]; exact q
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp q'

end ops

/-- **(stable), the window part.** For the exact stiffness data of Lemma
gap-face (constants uniform in `M`, chosen equal at `k` and `-k`) and every
`θ_*>0`: `S=K_0^{-1}E` with `‖S‖≤πN/(cθ_*)` and `‖B_0S‖≤2|A|π√N/(cθ_*)`,
`K_0` the Liouville operator of `R=√H_ex`, `N=n+1`. -/
theorem stable_window_exact : ∃ ε0,0<ε0 ∧ ∃ A0 c A : ℝ,0<c ∧ ∀ (M : ℕ) [NeZero M] {ε : ℝ},0<ε → ε ≤ ε0 →
    ∀ n : ℕ,A0 ≤ ε*((n+1:ℕ):ℝ) →
    ∃ φ : Face M → Fin (n+1) → Fin (n+1) → ℝ,∃ θ : Face M → Fin (n+1) → ℝ,
      (∀ k j l,∑ i,φ k j i*φ k l i=if j=l then 1 else 0) ∧ (∀ k j,θ k j ∈ Set.Icc 0 π) ∧
      (∀ k j,Bonded.realBlock (exactStiffness n M 1 1 ε) k *ᵥ φ k j=
        Bonded.hMode M ε k (-2*Real.cos (θ k j)) • φ k j) ∧
      ∀ θs,0<θs → ∃ S : QSpace n M →L[ℝ] QSpace n M,
        S.comp (kMap (energyRoot n M ε))=eMap φ θ θs ∧ S.comp (eMap φ θ θs)=S ∧
        ContinuousLinearMap.adjoint S=-S ∧ ‖S‖ ≤ π*((n+1:ℕ):ℝ)/(c*θs) ∧
        ‖bMap.comp S‖ ≤ 2*abs A*π*Real.sqrt ((n+1:ℕ):ℝ)/(c*θs) := by
  obtain ⟨ε0,ε00,A0,c,A,c0,hd⟩ := gap_face_data
  refine ⟨ε0,ε00,A0,c,A,c0,fun M _ ε hε hε0 n hA => ?_⟩
  obtain ⟨φ,θ,h,hθ,eigH,eig,gapc,up,upπ,amp,hφ,hθn⟩ := hd M hε hε0 n hA
  exact ⟨φ,θ,h,hθ,eigH,fun θs hθs => stable_window h hφ (energyRoot_symm ε) eig hθn c0 hθs
    (fun α => Real.sqrt_nonneg _) gapc up upπ amp⟩

end
end SlabHeat3D.EulerSum
