import SlabHeat3D.StableSym

/-! # M3, the proof of (stable): the equation in exact energy coordinates

Paper (technical.tex): "Suppose that `K_e^*` has unit vectors `u` with
`K_e^*u=o(1)`. For the term of size `n` change to energy coordinates of the
exact stiffness `H_ex=(E_μ qq^T)^{-1}`. Let `K_0` be the skew part in the
Gaussian coefficient form, `B_0` the face momentum derivative, `M_G=I+O(ε)`
the true Gram matrix, and `d` the true adjoint return applied to `u` in
these coordinates. The identity of Lemma quad-form gives
`n(-K_0+B_0^*B_0)u+nε²M_Gd=o(1)`."

`K_e` is defined in the Hartree energy coordinates. The same sector
polynomials are the centred quadratics `exQuad` of the exact coefficients
with the sector conditions (`exTrial_mem`, `quadSpace_exact`). Pairing
`K_e` with Lemma quad-form in exact coordinates (`exact_quad_form`) gives
`⟨Φ Y,K_eΦY'⟩_μ=n(2⟨K_0Y,Y'⟩+4⟨Y,Y'⟩_face)+nε²⟨Φ Y,O₂D_nO₂^{-1}ΦY'⟩_μ`
(`exTrial_effective`).
-/

namespace SlabHeat3D.EulerSum
open MeasureTheory Matrix Finset
open scoped Matrix InnerProductSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false

section change
variable {n M : ℕ} [NeZero M]

omit [NeZero M] in
theorem quad_change {K : Type*} [Fintype K] (Y N : Matrix K K ℝ) (w : K → ℝ) :
    (∑ a,∑ b,Y a b*((N *ᵥ w) a*(N *ᵥ w) b))=∑ a,∑ b,(Nᵀ*Y*N) a b*(w a*w b) := by
  rw [quad_dot,quad_dot,dotProduct_comm,dotProduct_mulVec,← mulVec_transpose,dotProduct_comm,
    mulVec_mulVec,mulVec_mulVec,Matrix.mul_assoc]

/-- A quadratic in one energy chart is a quadratic in another linearly related chart. -/
theorem energyQuadratic_change {R V : Matrix (Site n M) (Site n M) ℝ} (W : Matrix (Site n M) (Site n M) ℝ)
    (hW : W*V=R) (Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) (x : Phase n M) :
    energyQuadratic R Y x=energyQuadratic V ((chartMat W)ᵀ*Y*chartMat W) x := by
  have e : energyChart R x=chartMat W *ᵥ energyChart V x := by
    rw [energyChart_mat,energyChart_mat,mulVec_mulVec]
    congr 1
    simp [chartMat,fromBlocks_multiply,hW]
  unfold energyQuadratic
  rw [e,quad_change]

variable {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<(1:ℝ)^4)

/-- The exact and the Hartree charts: `R=(RU^{-1})U` and `U=(UΣR)R`. -/
theorem exact_from_hartree :
    energyRoot n M ε*(hartreeEnergyRoot n M one_pos zero_le_one hε hs)⁻¹*
      hartreeEnergyRoot n M one_pos zero_le_one hε hs=energyRoot n M ε := by
  rw [Matrix.mul_assoc,(physical_energy_root_inverse one_pos zero_le_one hε hs).1,Matrix.mul_one]

theorem hartree_from_exact (hε : 0≤ε) (V : Matrix (Site n M) (Site n M) ℝ) :
    V*gibbsCov n M 1 1 ε*energyRoot n M ε*energyRoot n M ε=V := by
  have u := gibbs_cov_unit (n:=n) (M:=M) one_pos zero_le_one hε
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp u
  rw [Matrix.mul_assoc,energyRoot_mul_self hε,Matrix.mul_assoc,
    show exactStiffness n M 1 1 ε=(gibbsCov n M 1 1 ε)⁻¹ from rfl,Matrix.mul_nonsing_inv _ hd,Matrix.mul_one]

/-- The Hartree coefficient of an exact coefficient. -/
def toHartree (Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) :
    Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ :=
  (chartMat (energyRoot n M ε*(hartreeEnergyRoot n M one_pos zero_le_one hε hs)⁻¹))ᵀ*Y*
    chartMat (energyRoot n M ε*(hartreeEnergyRoot n M one_pos zero_le_one hε hs)⁻¹)

/-- The exact coefficient of a Hartree coefficient. -/
def toExact (ε : ℝ) (U : Matrix (Site n M) (Site n M) ℝ) (C : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) :
    Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ :=
  (chartMat (U*gibbsCov n M 1 1 ε*energyRoot n M ε))ᵀ*C*chartMat (U*gibbsCov n M 1 1 ε*energyRoot n M ε)

theorem exQuad_hartree (Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) :
    exQuad ε Y=physicalO2 one_pos zero_le_one hε hs (toHartree hε hs Y) := by
  have e (x : Phase n M) := energyQuadratic_change _ (exact_from_hartree hε hs) Y x
  funext x
  simp only [exQuad,physicalO2,centeredEnergyQuadratic,toHartree,e]

theorem physicalO2_exact (C : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) :
    physicalO2 one_pos zero_le_one hε hs C=
      exQuad ε (toExact ε (hartreeEnergyRoot n M one_pos zero_le_one hε hs) C) := by
  have e (x : Phase n M) := energyQuadratic_change _
    (hartree_from_exact hε (hartreeEnergyRoot n M one_pos zero_le_one hε hs)) C x
  funext x
  simp only [exQuad,physicalO2,centeredEnergyQuadratic,toExact,e]

theorem chart_conj_symm (N : Matrix (Site n M) (Site n M) ℝ)
    {Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ} (hY : Yᵀ=Y) :
    ((chartMat N)ᵀ*Y*chartMat N)ᵀ=(chartMat N)ᵀ*Y*chartMat N := by
  rw [transpose_mul,transpose_mul,transpose_transpose,hY,Matrix.mul_assoc]

end change

/-! ### The sector polynomials in exact coefficients -/

section trial
variable {n M : ℕ} [NeZero M] {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<(1:ℝ)^4)
include hε

omit hε in
theorem exQuad_temperate (ε : ℝ) (Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) :
    Function.HasTemperateGrowth (exQuad (n:=n) (M:=M) ε Y) :=
  (centered_energy_quadratic_poly 1 1 ε _ Y).temperate

/-- `Φ Y`: the centred exact quadratic as a Gibbs `L²` vector. -/
def exTrial (Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) : Lp ℝ 2 (gibbs n M 1 1 ε) :=
  realTrial one_pos zero_le_one hε (exQuad_temperate ε Y)

include hs

/-- A sector exact coefficient gives a vector of `quadSpace`, the image of
its Hartree coefficient. -/
theorem exTrial_sector {Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ} (hY : SectorSym Y) :
    toHartree hε hs Y ∈ sectorCoeff (n:=n) (M:=M) one_pos zero_le_one hε hs ∧
      o2Lin one_pos zero_le_one hε hs (toHartree hε hs Y)=exTrial hε Y := by
  refine ⟨⟨chart_conj_symm _ hY.1,?_⟩,?_⟩
  · rw [← exQuad_hartree hε hs]; exact (exQuad_inSector hε hY.1).mpr hY
  · exact real_trial_congr one_pos zero_le_one hε (physicalO2_temperate one_pos zero_le_one hε hs _)
      (exQuad_temperate ε Y) (exQuad_hartree hε hs Y).symm

theorem exTrial_mem {Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ} (hY : SectorSym Y) :
    exTrial hε Y ∈ quadSpace (n:=n) (M:=M) one_pos zero_le_one hε hs :=
  ⟨⟨_,(exTrial_sector hε hs hY).1⟩,(exTrial_sector hε hs hY).2⟩

/-- **Every vector of `quadSpace` is `Φ Y` for a sector exact coefficient `Y`.** -/
theorem quadSpace_exact (u : quadSpace (n:=n) (M:=M) one_pos zero_le_one hε hs) :
    ∃ Y,SectorSym Y ∧ exTrial hε Y=(u : Lp ℝ 2 (gibbs n M 1 1 ε)) := by
  obtain ⟨C,hC⟩ := LinearMap.mem_range.mp u.2
  set C0 : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ := C.1 with hC0
  have h1 : C0ᵀ=C0 := C.2.1
  have h2 : InSector (physicalO2 one_pos zero_le_one hε hs C0) := C.2.2
  have h3 : o2Sector one_pos zero_le_one hε hs C=o2Lin one_pos zero_le_one hε hs C0 := rfl
  refine ⟨toExact ε (hartreeEnergyRoot n M one_pos zero_le_one hε hs) C0,?_,?_⟩
  · refine (exQuad_inSector hε (chart_conj_symm _ h1)).mp ?_
    have := physicalO2_exact hε hs C0
    unfold toExact at this
    rw [← this]; exact h2
  · rw [← hC,h3]
    exact real_trial_congr one_pos zero_le_one hε (exQuad_temperate ε _)
      (physicalO2_temperate one_pos zero_le_one hε hs _) (physicalO2_exact hε hs C0).symm

end trial

/-! ### `K_e` in exact coefficients -/

section pair
variable {n M : ℕ} [NeZero M] {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<(1:ℝ)^4)

/-- `K_0` is skew for the coefficient pairing. -/
theorem frob_liouv_skew {R : Matrix (Site n M) (Site n M) ℝ} (hR : Rᵀ=R)
    (Y Y' : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) :
    frob Y (liouv R Y')=-frob (liouv R Y) Y' := by
  have h := liouv_skew hR (Y+Y')
  have a (Z Z' : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) : liouv R (Z+Z')=liouv R Z+liouv R Z' := by
    simp only [liouv,Matrix.mul_add,Matrix.add_mul]; abel
  have fa (A B C : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) : frob (A+B) C=frob A C+frob B C := by
    simp only [frob,add_apply,add_mul,Finset.sum_add_distrib]
  have fb (A B C : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) : frob A (B+C)=frob A B+frob A C := by
    simp only [frob,add_apply,mul_add,Finset.sum_add_distrib]
  rw [a,fa,fb,fb,liouv_skew hR,liouv_skew hR,frob_comm Y' (liouv R Y)] at h
  linarith

/-- `K_e` applied to `O₂C`, paired with a vector of `quadSpace`. -/
theorem effective_inner (u : quadSpace (n:=n) (M:=M) one_pos zero_le_one hε hs)
    (C : sectorCoeff (n:=n) (M:=M) one_pos zero_le_one hε hs) :
    ⟪u,effectiveMatrix (n:=n) (M:=M) one_pos zero_le_one hε hs (o2Equiv one_pos zero_le_one hε hs C)⟫_ℝ=
      ⟪(u : Lp ℝ 2 (gibbs n M 1 1 ε)),kO2Lin one_pos zero_le_one hε hs C+
        ((n:ℝ)*ε^2) • o2Lin one_pos zero_le_one hε hs (dnLin one_pos zero_le_one hε hs C)⟫_ℝ := by
  have e : effectiveMatrix (n:=n) (M:=M) one_pos zero_le_one hε hs (o2Equiv one_pos zero_le_one hε hs C)=
      (quadSpace (n:=n) (M:=M) one_pos zero_le_one hε hs).orthogonalProjection
        (kO2Lin one_pos zero_le_one hε hs C+
          ((n:ℝ)*ε^2) • o2Lin one_pos zero_le_one hε hs (dnLin one_pos zero_le_one hε hs C)) := by
    simp only [effectiveMatrix,LinearMap.coe_toContinuousLinearMap',LinearMap.coe_comp,Function.comp_apply,
      LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,Submodule.coe_subtype,LinearMap.add_apply,
      LinearMap.smul_apply,ContinuousLinearMap.coe_coe]
  rw [e]
  exact Submodule.inner_orthogonalProjection_eq_of_mem_left u _

theorem o2Equiv_exTrial {Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ} (hY : SectorSym Y) :
    o2Equiv one_pos zero_le_one hε hs ⟨_,(exTrial_sector hε hs hY).1⟩=⟨exTrial hε Y,exTrial_mem hε hs hY⟩ := by
  apply Subtype.ext
  exact (exTrial_sector hε hs hY).2

/-- **`K_e` in exact coefficients.** For sector coefficients `Y,Y'`,
`⟨ΦY,K_eΦY'⟩_μ=n(2⟨K_0Y,Y'⟩+4⟨Y,Y'⟩_face)+nε²⟨ΦY,O₂D_nC'⟩_μ`, `C'` the
Hartree coefficient of `Y'`. -/
theorem exTrial_effective {Y Y' : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ}
    (hY : SectorSym Y) (hY' : SectorSym Y') :
    ⟪(⟨exTrial hε Y,exTrial_mem hε hs hY⟩ : quadSpace (n:=n) (M:=M) one_pos zero_le_one hε hs),
      effectiveMatrix (n:=n) (M:=M) one_pos zero_le_one hε hs ⟨exTrial hε Y',exTrial_mem hε hs hY'⟩⟫_ℝ=
      (n:ℝ)*(2*frob (liouv (energyRoot n M ε) Y) Y'+4*faceFrob Y Y')+
        ((n:ℝ)*ε^2)*⟪exTrial hε Y,o2Lin one_pos zero_le_one hε hs
          (dnLin one_pos zero_le_one hε hs (toHartree hε hs Y'))⟫_ℝ := by
  rw [← o2Equiv_exTrial hε hs hY',effective_inner,inner_add_right,real_inner_smul_right]
  congr 1
  have ht : Function.HasTemperateGrowth (transitK 1 1 ε (exQuad (n:=n) (M:=M) ε Y')) := by
    rw [exQuad_hartree hε hs]; exact transitK_O2_temperate one_pos zero_le_one hε hs _
  have hk : kO2Lin one_pos zero_le_one hε hs (toHartree hε hs Y')=realTrial one_pos zero_le_one hε ht :=
    real_trial_congr one_pos zero_le_one hε (transitK_O2_temperate one_pos zero_le_one hε hs _) ht
      (by rw [exQuad_hartree hε hs])
  show ⟪exTrial hε Y,kO2Lin one_pos zero_le_one hε hs (toHartree hε hs Y')⟫_ℝ=_
  rw [hk]
  show ⟪realTrial one_pos zero_le_one hε (exQuad_temperate ε Y),_⟫_ℝ=_
  rw [real_trial_inner]
  simp only [transitK]
  have e : (fun x => exQuad ε Y x*(-(n:ℝ)*generator 1 1 ε 0 (exQuad ε Y') x))=
      fun x => (n:ℝ)*(exQuad ε Y x*(-generator 1 1 ε 0 (exQuad ε Y') x)) := by
    funext x; ring
  rw [e,integral_const_mul,exact_quad_form hε hY.1 hY'.1,frob_liouv_skew (energyRoot_symm ε)]
  ring

end pair

/-! ### The equation on the sector coefficients -/

section eqn
variable {n M : ℕ} [NeZero M]

omit [NeZero M] in
theorem sub_add' {ι : Type*} (A B : Matrix ι ι ℝ) (f g : ι → ι) :
    (A+B).submatrix f g=A.submatrix f g+B.submatrix f g := rfl

omit [NeZero M] in
theorem sub_smul' {ι : Type*} (c : ℝ) (A : Matrix ι ι ℝ) (f g : ι → ι) :
    (c • A).submatrix f g=c • A.submatrix f g := rfl

/-- The sector coefficients `V_s` inside `QSpace`. -/
def secSub : Submodule ℝ (QSpace n M) where
  carrier := {v | SectorSym (toMat v)}
  add_mem' {v w} hv hw := by
    have e : toMat (v+w)=toMat v+toMat w := rfl
    obtain ⟨a0,a1,a2,a3⟩ := hv
    obtain ⟨b0,b1,b2,b3⟩ := hw
    show SectorSym (toMat (v+w))
    rw [e]
    refine ⟨by rw [transpose_add,a0,b0],fun c => ?_,fun b => ?_,?_⟩
    · rw [sub_add',a1,b1]
    · rw [sub_add',a2,b2]
    · rw [sub_add',a3,b3,neg_add]
  zero_mem' := by
    show SectorSym (toMat 0)
    have e : toMat (0 : QSpace n M)=0 := rfl
    rw [e]
    exact ⟨transpose_zero,fun c => rfl,fun b => rfl,by rw [neg_zero]; rfl⟩
  smul_mem' c v hv := by
    have e : toMat (c • v)=c • toMat v := rfl
    obtain ⟨a0,a1,a2,a3⟩ := hv
    show SectorSym (toMat (c • v))
    rw [e]
    refine ⟨by rw [transpose_smul,a0],fun b => ?_,fun b => ?_,?_⟩
    · rw [sub_smul',a1]
    · rw [sub_smul',a2]
    · rw [sub_smul',a3,smul_neg]

theorem mem_secSub {v : QSpace n M} : v ∈ secSub (n:=n) (M:=M) ↔ SectorSym (toMat v) := Iff.rfl

/-- The matrix of a coefficient vector, as a linear map. -/
def toMatL : QSpace n M →ₗ[ℝ] Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ where
  toFun := toMat
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<(1:ℝ)^4)

/-- The Hartree coefficient, as a linear map. -/
def toHartreeL : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ →ₗ[ℝ]
    Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ where
  toFun := toHartree hε hs
  map_add' Y Y' := by simp only [toHartree,Matrix.mul_add,Matrix.add_mul]
  map_smul' c Y := by simp only [toHartree,Matrix.mul_smul,Matrix.smul_mul,RingHom.id_apply]

/-- **`Φ`**: a coefficient vector to its centred exact quadratic in `L²(μ)`. -/
def phiMap : QSpace n M →L[ℝ] Lp ℝ 2 (gibbs n M 1 1 ε) :=
  LinearMap.toContinuousLinearMap ((o2Lin one_pos zero_le_one hε hs).comp ((toHartreeL hε hs).comp toMatL))

/-- `Ψ=O₂D_n` in the exact coefficients. -/
def psiMap : QSpace n M →L[ℝ] Lp ℝ 2 (gibbs n M 1 1 ε) :=
  LinearMap.toContinuousLinearMap ((o2Lin one_pos zero_le_one hε hs).comp
    ((dnLin one_pos zero_le_one hε hs).comp ((toHartreeL hε hs).comp toMatL)))

theorem phiMap_apply (v : QSpace n M) : phiMap (n:=n) (M:=M) hε hs v=exTrial hε (toMat v) :=
  real_trial_congr one_pos zero_le_one hε (physicalO2_temperate one_pos zero_le_one hε hs _)
    (exQuad_temperate ε _) (exQuad_hartree hε hs _).symm

theorem psiMap_apply (v : QSpace n M) :
    psiMap (n:=n) (M:=M) hε hs v=o2Lin one_pos zero_le_one hε hs (dnLin one_pos zero_le_one hε hs (toHartree hε hs (toMat v))) :=
  rfl

theorem phiMap_mem {v : QSpace n M} (hv : v ∈ secSub (n:=n) (M:=M)) :
    phiMap (n:=n) (M:=M) hε hs v ∈ quadSpace (n:=n) (M:=M) one_pos zero_le_one hε hs := by
  rw [phiMap_apply]; exact exTrial_mem hε hs hv

/-- `d`: the true adjoint return applied to `u`, in the exact coefficients. -/
def dVec (y : QSpace n M) : QSpace n M :=
  (1/2:ℝ) • (secSub (n:=n) (M:=M)).starProjection
    (ContinuousLinearMap.adjoint (psiMap (n:=n) (M:=M) hε hs) (phiMap (n:=n) (M:=M) hε hs y))

/-- `z`: the residual `K_e^*u`, in the exact coefficients. -/
def zVec (w : Lp ℝ 2 (gibbs n M 1 1 ε)) : QSpace n M :=
  (1/(2*n):ℝ) • (secSub (n:=n) (M:=M)).starProjection (ContinuousLinearMap.adjoint (phiMap (n:=n) (M:=M) hε hs) w)

theorem proj_inner {v : QSpace n M} (hv : v ∈ secSub (n:=n) (M:=M)) (x : QSpace n M) :
    ⟪(secSub (n:=n) (M:=M)).starProjection x,v⟫_ℝ=⟪x,v⟫_ℝ := by
  rw [Submodule.inner_starProjection_left_eq_right,Submodule.starProjection_eq_self_iff.mpr hv]

theorem dVec_inner (y : QSpace n M) {v : QSpace n M} (hv : v ∈ secSub (n:=n) (M:=M)) :
    ⟪dVec (n:=n) (M:=M) hε hs y,v⟫_ℝ=(1/2)*⟪phiMap (n:=n) (M:=M) hε hs y,psiMap (n:=n) (M:=M) hε hs v⟫_ℝ := by
  rw [dVec,real_inner_smul_left,proj_inner hv,ContinuousLinearMap.adjoint_inner_left]

theorem zVec_inner (w : Lp ℝ 2 (gibbs n M 1 1 ε)) {v : QSpace n M} (hv : v ∈ secSub (n:=n) (M:=M)) :
    ⟪zVec (n:=n) (M:=M) hε hs w,v⟫_ℝ=(1/(2*n))*⟪w,phiMap (n:=n) (M:=M) hε hs v⟫_ℝ := by
  rw [zVec,real_inner_smul_left,proj_inner hv,ContinuousLinearMap.adjoint_inner_left]

theorem dVec_mem (y : QSpace n M) : dVec (n:=n) (M:=M) hε hs y ∈ secSub (n:=n) (M:=M) :=
  Submodule.smul_mem _ _ (Submodule.starProjection_apply_mem _ _)

theorem zVec_mem (w : Lp ℝ 2 (gibbs n M 1 1 ε)) : zVec (n:=n) (M:=M) hε hs w ∈ secSub (n:=n) (M:=M) :=
  Submodule.smul_mem _ _ (Submodule.starProjection_apply_mem _ _)

include hε in
theorem kMap_mem {y : QSpace n M} (hy : y ∈ secSub (n:=n) (M:=M)) :
    kMap (energyRoot n M ε) y ∈ secSub (n:=n) (M:=M) :=
  sectorSym_liouv hε hy

theorem faceMap_mem {y : QSpace n M} (hy : y ∈ secSub (n:=n) (M:=M)) : faceMap y ∈ secSub (n:=n) (M:=M) :=
  sectorSym_faceProj hy

omit [NeZero M] in
theorem eq_of_orth {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (S : Submodule ℝ V) {X : V}
    (hX : X ∈ S) (h : ∀ v ∈ S,⟪X,v⟫_ℝ=0) : X=0 :=
  inner_self_eq_zero.mp (h X hX)

/-- `K_e` between two coefficient vectors. -/
theorem effective_phi {y v : QSpace n M} (hy : y ∈ secSub (n:=n) (M:=M)) (hv : v ∈ secSub (n:=n) (M:=M)) :
    ⟪((ContinuousLinearMap.adjoint (effectiveMatrix (n:=n) (M:=M) one_pos zero_le_one hε hs)
        ⟨phiMap (n:=n) (M:=M) hε hs y,phiMap_mem hε hs hy⟩ : quadSpace (n:=n) (M:=M) one_pos zero_le_one hε hs) :
          Lp ℝ 2 (gibbs n M 1 1 ε)),phiMap (n:=n) (M:=M) hε hs v⟫_ℝ=
      (n:ℝ)*(2*frob (liouv (energyRoot n M ε) (toMat y)) (toMat v)+4*faceFrob (toMat y) (toMat v))+
        ((n:ℝ)*ε^2)*⟪phiMap (n:=n) (M:=M) hε hs y,psiMap (n:=n) (M:=M) hε hs v⟫_ℝ := by
  have e1 : (⟨phiMap (n:=n) (M:=M) hε hs y,phiMap_mem hε hs hy⟩ : quadSpace (n:=n) (M:=M) one_pos zero_le_one hε hs)=
      ⟨exTrial hε (toMat y),exTrial_mem hε hs hy⟩ := Subtype.ext (phiMap_apply hε hs y)
  have e2 : (⟨phiMap (n:=n) (M:=M) hε hs v,phiMap_mem hε hs hv⟩ : quadSpace (n:=n) (M:=M) one_pos zero_le_one hε hs)=
      ⟨exTrial hε (toMat v),exTrial_mem hε hs hv⟩ := Subtype.ext (phiMap_apply hε hs v)
  have c : ⟪((ContinuousLinearMap.adjoint (effectiveMatrix (n:=n) (M:=M) one_pos zero_le_one hε hs)
        ⟨phiMap (n:=n) (M:=M) hε hs y,phiMap_mem hε hs hy⟩ : quadSpace (n:=n) (M:=M) one_pos zero_le_one hε hs) :
          Lp ℝ 2 (gibbs n M 1 1 ε)),phiMap (n:=n) (M:=M) hε hs v⟫_ℝ=
      ⟪ContinuousLinearMap.adjoint (effectiveMatrix (n:=n) (M:=M) one_pos zero_le_one hε hs)
        ⟨phiMap (n:=n) (M:=M) hε hs y,phiMap_mem hε hs hy⟩,
        (⟨phiMap (n:=n) (M:=M) hε hs v,phiMap_mem hε hs hv⟩ : quadSpace (n:=n) (M:=M) one_pos zero_le_one hε hs)⟫_ℝ :=
    rfl
  rw [c,ContinuousLinearMap.adjoint_inner_left,e1,e2,exTrial_effective hε hs hy hv,psiMap_apply,phiMap_apply]

/-- The equation for a residual `w` with the pairing of `K_e^*u`. -/
theorem equation_of_pairing (hn : 0<n) {y : QSpace n M} (hy : y ∈ secSub (n:=n) (M:=M))
    (w : Lp ℝ 2 (gibbs n M 1 1 ε))
    (hw : ∀ v ∈ secSub (n:=n) (M:=M),⟪w,phiMap (n:=n) (M:=M) hε hs v⟫_ℝ=
      (n:ℝ)*(2*frob (liouv (energyRoot n M ε) (toMat y)) (toMat v)+4*faceFrob (toMat y) (toMat v))+
        ((n:ℝ)*ε^2)*⟪phiMap (n:=n) (M:=M) hε hs y,psiMap (n:=n) (M:=M) hε hs v⟫_ℝ) :
    kMap (energyRoot n M ε) y+(2:ℝ) • faceMap y+ε^2 • dVec (n:=n) (M:=M) hε hs y=zVec (n:=n) (M:=M) hε hs w := by
  have np : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  refine sub_eq_zero.mp (eq_of_orth _ (Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (kMap_mem hε hy)
      (Submodule.smul_mem _ _ (faceMap_mem hy))) (Submodule.smul_mem _ _ (dVec_mem hε hs y))) (zVec_mem hε hs _))
    fun v hv => ?_)
  have k1 : ⟪kMap (energyRoot n M ε) y,v⟫_ℝ=frob (liouv (energyRoot n M ε) (toMat y)) (toMat v) :=
    eu_inner_mat _ _
  have k2 : ⟪faceMap y,v⟫_ℝ=faceFrob (toMat y) (toMat v) := by
    rw [eu_inner_mat,toMat_faceMap,faceFrob_symm hy.1 hv.1]
  rw [inner_sub_left,inner_add_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,k1,k2,
    dVec_inner hε hs y hv,zVec_inner hε hs _ hv,hw v hv]
  field_simp
  ring

/-- **The energy equation in exact coordinates.** If `u=Φy` with `y` a
sector coefficient, then `-(-K_0)y+B_0^*B_0y+ε²d=z` with `B_0^*B_0=2·faceProj`,
`d` the adjoint return applied to `u` and `z` the coefficient of `K_e^*u/(2n)`. -/
theorem stable_equation (hn : 0<n) {y : QSpace n M} (hy : y ∈ secSub (n:=n) (M:=M)) :
    kMap (energyRoot n M ε) y+(2:ℝ) • faceMap y+ε^2 • dVec (n:=n) (M:=M) hε hs y=
      zVec (n:=n) (M:=M) hε hs ((ContinuousLinearMap.adjoint (effectiveMatrix (n:=n) (M:=M) one_pos zero_le_one hε hs)
        ⟨phiMap (n:=n) (M:=M) hε hs y,phiMap_mem hε hs hy⟩ : quadSpace (n:=n) (M:=M) one_pos zero_le_one hε hs) :
          Lp ℝ 2 (gibbs n M 1 1 ε)) :=
  equation_of_pairing hε hs hn hy _ fun _ hv => effective_phi hε hs hy hv

/-- `‖z‖≤‖Φ‖‖K_e^*u‖/(2n)`. -/
theorem zVec_norm (w : Lp ℝ 2 (gibbs n M 1 1 ε)) :
    ‖zVec (n:=n) (M:=M) hε hs w‖ ≤ (1/(2*n))*(‖phiMap (n:=n) (M:=M) hε hs‖*‖w‖) := by
  rw [zVec,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ‖(secSub (n:=n) (M:=M)).starProjection (ContinuousLinearMap.adjoint (phiMap (n:=n) (M:=M) hε hs) w)‖
      ≤ ‖ContinuousLinearMap.adjoint (phiMap (n:=n) (M:=M) hε hs) w‖ := Submodule.norm_starProjection_apply_le _ _
    _ ≤ ‖ContinuousLinearMap.adjoint (phiMap (n:=n) (M:=M) hε hs)‖*‖w‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖phiMap (n:=n) (M:=M) hε hs‖*‖w‖ := by rw [LinearIsometryEquiv.norm_map]

/-- `‖d‖≤‖Ψ‖‖u‖/2`. -/
theorem dVec_norm (y : QSpace n M) :
    ‖dVec (n:=n) (M:=M) hε hs y‖ ≤ (1/2)*(‖psiMap (n:=n) (M:=M) hε hs‖*‖phiMap (n:=n) (M:=M) hε hs y‖) := by
  rw [dVec,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ‖(secSub (n:=n) (M:=M)).starProjection (ContinuousLinearMap.adjoint (psiMap (n:=n) (M:=M) hε hs) (phiMap (n:=n) (M:=M) hε hs y))‖
      ≤ ‖ContinuousLinearMap.adjoint (psiMap (n:=n) (M:=M) hε hs) (phiMap (n:=n) (M:=M) hε hs y)‖ := Submodule.norm_starProjection_apply_le _ _
    _ ≤ ‖ContinuousLinearMap.adjoint (psiMap (n:=n) (M:=M) hε hs)‖*‖phiMap (n:=n) (M:=M) hε hs y‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖psiMap (n:=n) (M:=M) hε hs‖*‖phiMap (n:=n) (M:=M) hε hs y‖ := by rw [LinearIsometryEquiv.norm_map]

/-- `⟨y,d⟩=⟨u,O₂D_nO₂^{-1}u⟩/2`: the return form of `u=Φy`. -/
theorem dVec_return {y : QSpace n M} (hy : y ∈ secSub (n:=n) (M:=M)) :
    ⟪y,dVec (n:=n) (M:=M) hε hs y⟫_ℝ=(1/2)*⟪phiMap (n:=n) (M:=M) hε hs y,psiMap (n:=n) (M:=M) hε hs y⟫_ℝ := by
  rw [real_inner_comm,dVec_inner hε hs y hy]

end eqn

end
end SlabHeat3D.EulerSum
