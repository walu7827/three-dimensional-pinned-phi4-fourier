import SlabHeat3D.StableQuadExact

/-! # M3, the proof of (stable): symmetric coefficients

Paper (technical.tex): "Let `K_0` be the skew part in the Gaussian
coefficient form, `B_0` the face momentum derivative". The quadratic
coefficients of the paper are symmetric matrices. On all matrices the
operators `K_0` and `E` commute with transposition (`kMap_transpose`,
`eMap_transpose`), hence so does `S=K_0^{-1}E` (`stable_commute`). The face
momentum derivative of the symmetric coefficient `Y` is `B_0Y=√2 b(Y)` with
`b` the face rows of the symmetrization, `B_0^*B_0Y=2·faceProj Y`
(`bStab_adjoint`), and `‖B_0S‖≤√2‖bS‖` (`bStab_comp`).
-/

namespace SlabHeat3D.EulerSum
open MeasureTheory Matrix Finset
open scoped Matrix InnerProductSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-! ### The window commutes with transposition -/

section win
variable {n M : ℕ} [NeZero M]

omit [NeZero M] in
theorem winMask_comm (θ : Face M → Fin (n+1) → ℝ) (θs : ℝ) (α β : Face M × Fin (n+1)) :
    winMask θ θs α β=winMask θ θs β α := by
  have e : winPair θ θs α β ↔ winPair θ θs β α := by
    unfold winPair
    constructor <;> rintro ⟨a,b,c,d,e,f⟩ <;> exact ⟨a.symm,Ne.symm b,e,f,c,d⟩
  unfold winMask
  by_cases w : winPair θ θs α β
  · rw [if_pos w,if_pos (e.1 w)]
  · rw [if_neg w,if_neg (fun q => w (e.2 q))]

theorem modeCoef_transpose {φ : Face M → Fin (n+1) → Fin (n+1) → ℝ} (hφ : ∀ k,φ (-k)=φ k)
    (Z : Matrix (Site n M) (Site n M) ℝ) (α β : Face M × Fin (n+1)) :
    modeCoef φ Zᵀ α β=modeCoef φ Z (-β.1,β.2) (-α.1,α.2) := by
  have hU (s : Site n M) (α : Face M × Fin (n+1)) : modeU φ s α=star (modeU φ s (-α.1,α.2)) := by
    rw [modeU_conj hφ]; simp
  rw [modeCoef_sum,modeCoef_sum,Finset.sum_comm]
  refine sum_congr rfl fun t _ => sum_congr rfl fun s _ => ?_
  rw [transpose_apply,modeU_conj hφ s α,hU t β]; ring

theorem winC_expand (φ : Face M → Fin (n+1) → Fin (n+1) → ℝ) (θ : Face M → Fin (n+1) → ℝ) (θs : ℝ)
    (Z : Matrix (Site n M) (Site n M) ℝ) (s t : Site n M) :
    winC φ θ θs Z s t=((M:ℂ)^4)⁻¹*∑ α,∑ β,modeU φ s α*winCoef φ θ θs Z α β*star (modeU φ t β) := by
  simp only [winC,Matrix.smul_apply,Matrix.mul_apply,conjTranspose_apply,smul_eq_mul,Finset.sum_mul]
  rw [Finset.sum_comm]

/-- **The window commutes with transposition.** -/
theorem winSite_transpose {φ : Face M → Fin (n+1) → Fin (n+1) → ℝ} (hφ : ∀ k,φ (-k)=φ k)
    {θ : Face M → Fin (n+1) → ℝ} (hθ : ∀ k,θ (-k)=θ k) (θs : ℝ) (Z : Matrix (Site n M) (Site n M) ℝ) :
    winSite φ θ θs Zᵀ=(winSite φ θ θs Z)ᵀ := by
  have hU (s : Site n M) (α : Face M × Fin (n+1)) : modeU φ s α=star (modeU φ s (-α.1,α.2)) := by
    rw [modeU_conj hφ]; simp
  ext s t
  simp only [winSite,of_apply,transpose_apply]
  congr 1
  rw [winC_expand,winC_expand]
  congr 1
  rw [Finset.sum_comm]
  refine Fintype.sum_equiv modeNeg _ _ fun β => ?_
  refine Fintype.sum_equiv modeNeg _ _ fun α => ?_
  rw [modeNeg_apply,modeNeg_apply,← modeU_conj hφ t β,← hU s α]
  simp only [winCoef,modeCoef_transpose hφ,winMask_neg hθ,winMask_comm θ θs β α]
  ring

omit [NeZero M] in
theorem symPart_transpose (Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) :
    symPart Yᵀ=(symPart Y)ᵀ := by
  ext i j; simp [symPart,toBlocks₁₁,toBlocks₂₂]; ring

omit [NeZero M] in
theorem rotPart_transpose (Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) :
    rotPart Yᵀ=-(rotPart Y)ᵀ := by
  ext i j; simp [rotPart,toBlocks₁₂,toBlocks₂₁]; ring

/-- **`E` commutes with transposition.** -/
theorem winE_transpose {φ : Face M → Fin (n+1) → Fin (n+1) → ℝ} (hφ : ∀ k,φ (-k)=φ k)
    {θ : Face M → Fin (n+1) → ℝ} (hθ : ∀ k,θ (-k)=θ k) (θs : ℝ)
    (Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) :
    winE φ θ θs Yᵀ=(winE φ θ θs Y)ᵀ := by
  have neg (Z : Matrix (Site n M) (Site n M) ℝ) : winSite φ θ θs (-Z)=-winSite φ θ θs Z := by
    have := winSite_smul φ θ θs (-1) Z
    simpa using this
  rw [winE,winE,fromBlocks_transpose,symPart_transpose,rotPart_transpose,neg,winSite_transpose hφ hθ,
    winSite_transpose hφ hθ,transpose_neg,neg_neg]

/-- **`K_0` commutes with transposition.** -/
theorem liouv_transpose (R : Matrix (Site n M) (Site n M) ℝ)
    (Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) : liouv R Yᵀ=(liouv R Y)ᵀ := by
  simp only [liouv,transpose_add,transpose_mul,transpose_transpose]; abel

end win

/-! ### Transposition on the coefficient space -/

section tr
variable {n M : ℕ} [NeZero M]

/-- Transposition of coefficients, an isometry of `QSpace`. -/
def tMap : QSpace n M →L[ℝ] QSpace n M :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.prodComm (SlabCoord (Site n M)) (SlabCoord (Site n M)))).toContinuousLinearEquiv.toContinuousLinearMap

theorem tMap_apply (v : QSpace n M) (i j : SlabCoord (Site n M)) : tMap v (i,j)=v (j,i) := rfl

theorem toMat_tMap (v : QSpace n M) : toMat (tMap v)=(toMat v)ᵀ := rfl

theorem tMap_tMap : (tMap (n:=n) (M:=M)).comp tMap=ContinuousLinearMap.id ℝ _ := by
  ext1 v; refine toMat_inj ?_; rfl

theorem tMap_norm (v : QSpace n M) : ‖tMap v‖=‖v‖ :=
  LinearIsometryEquiv.norm_map _ v

theorem kMap_transpose (R : Matrix (Site n M) (Site n M) ℝ) : tMap.comp (kMap R)=(kMap R).comp tMap := by
  ext1 v; refine toMat_inj ?_
  show (toMat (kMap R v))ᵀ=toMat (kMap R (tMap v))
  exact (liouv_transpose R (toMat v)).symm

theorem eMap_transpose {φ : Face M → Fin (n+1) → Fin (n+1) → ℝ} (hφ : ∀ k,φ (-k)=φ k)
    {θ : Face M → Fin (n+1) → ℝ} (hθ : ∀ k,θ (-k)=θ k) (θs : ℝ) :
    tMap.comp (eMap φ θ θs)=(eMap φ θ θs).comp tMap := by
  ext1 v; refine toMat_inj ?_
  show (toMat (eMap φ θ θs v))ᵀ=toMat (eMap φ θ θs (tMap v))
  exact (winE_transpose hφ hθ θs (toMat v)).symm

/-- **`S` is unique**, hence commutes with every involution commuting
with `K` and `E`: on the range of `E` the operator `K` is injective, hence
onto in finite dimension, and `S` vanishes off it. -/
theorem commute_of_inverse {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {K E S T : V →L[ℝ] V} (hSK : S.comp K=E) (hSE : S.comp E=S) (hEE : E.comp E=E) (hKE : K.comp E=E.comp K)
    (hTK : T.comp K=K.comp T) (hTE : T.comp E=E.comp T) (hTT : T.comp T=ContinuousLinearMap.id ℝ V) :
    T.comp S=S.comp T := by
  set D := T.comp (S.comp T)-S
  have DK : D.comp K=0 := by
    ext1 v
    have a := congrArg (fun f : V →L[ℝ] V => f v) hSK
    have b := congrArg (fun f : V →L[ℝ] V => f v) hTK
    have c := congrArg (fun f : V →L[ℝ] V => f (T v)) hSK
    have d := congrArg (fun f : V →L[ℝ] V => f (T v)) hTE
    have e := congrArg (fun f : V →L[ℝ] V => f v) hTT
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] at a b c d e
    simp only [D,ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.zero_apply,
      b,c,a,d,e,sub_self]
  have DE : D.comp E=D := by
    ext1 v
    have a := congrArg (fun f : V →L[ℝ] V => f v) hSE
    have b := congrArg (fun f : V →L[ℝ] V => f v) hTE
    have c := congrArg (fun f : V →L[ℝ] V => f (T v)) hSE
    simp only [ContinuousLinearMap.comp_apply] at a b c
    simp only [D,ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply,b,c,a]
  -- `K` maps the range of `E` onto itself
  have maps : ∀ x ∈ LinearMap.range (E : V →ₗ[ℝ] V),(K : V →ₗ[ℝ] V) x ∈ LinearMap.range (E : V →ₗ[ℝ] V) := by
    rintro _ ⟨w,rfl⟩
    refine ⟨K w,?_⟩
    have := congrArg (fun f : V →L[ℝ] V => f w) hKE
    simp only [ContinuousLinearMap.comp_apply] at this
    exact this.symm
  set KF := (K : V →ₗ[ℝ] V).restrict maps
  have inj : Function.Injective KF := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    rintro ⟨_,⟨w,rfl⟩⟩ h
    have h' : K (E w)=0 := congrArg Subtype.val h
    have a := congrArg (fun f : V →L[ℝ] V => f (E w)) hSK
    have b := congrArg (fun f : V →L[ℝ] V => f w) hEE
    simp only [ContinuousLinearMap.comp_apply,h',map_zero] at a b
    apply Subtype.ext
    show E w=0
    rw [← b,← a]
  have surj := LinearMap.injective_iff_surjective.mp inj
  have D0 : D=0 := by
    ext1 v
    obtain ⟨⟨_,⟨w,rfl⟩⟩,hw⟩ := surj ⟨E v,v,rfl⟩
    have hw' : K (E w)=E v := congrArg Subtype.val hw
    have a := congrArg (fun f : V →L[ℝ] V => f v) DE
    have b := congrArg (fun f : V →L[ℝ] V => f (E w)) DK
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.zero_apply,hw'] at a b
    rw [ContinuousLinearMap.zero_apply,← a,b]
  ext1 v
  have h := congrArg (fun f : V →L[ℝ] V => f (T v)) D0
  have e := congrArg (fun f : V →L[ℝ] V => f v) hTT
  simp only [D,ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.zero_apply,
    ContinuousLinearMap.id_apply,sub_eq_zero] at h e
  simp only [ContinuousLinearMap.comp_apply]
  rw [← h,e]

end tr

/-! ### The face momentum derivative of symmetric coefficients -/

section face
variable {n M : ℕ} [NeZero M]

theorem faceFrob_weight (Y X : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) :
    faceFrob Y X=∑ r,∑ c,faceW r*(Y r c*X r c) := by
  have h (i0 : Fin (n+1)) (F : Fin (n+1) → Face M → ℝ) :
      (∑ x,∑ x_1,if x=i0 then F x x_1 else 0)=∑ x_1,F i0 x_1 := by
    rw [Finset.sum_eq_single i0 (fun b _ hb => by simp [hb]) (by simp)]; simp
  rw [Fintype.sum_sum_type]
  simp only [faceW,zero_mul,Finset.sum_const_zero,zero_add]
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum]
  simp only [add_mul,ite_mul,one_mul,zero_mul,Finset.sum_add_distrib,h,faceFrob,left,right]

/-- `⟨faceProj Y,X⟩=⟨Y,X⟩_face` after symmetrizing `X`, for symmetric `Y`. -/
theorem frob_faceProj {Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ} (hY : Yᵀ=Y)
    (X : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) :
    frob (faceProj Y) X=faceFrob Y ((1/2:ℝ) • (X+Xᵀ)) := by
  rw [faceFrob_weight]
  have sw : (∑ r,∑ c,faceW r*(Y r c*X c r))=∑ r,∑ c,faceW c*(Y r c*X r c) := by
    rw [Finset.sum_comm]
    refine sum_congr rfl fun r _ => sum_congr rfl fun c _ => ?_
    have := congrFun (congrFun hY r) c
    simp only [transpose_apply] at this
    rw [this]
  have : (∑ r,∑ c,faceW r*(Y r c*((1/2:ℝ) • (X+Xᵀ)) r c))=
      (1/2)*((∑ r,∑ c,faceW r*(Y r c*X r c))+∑ r,∑ c,faceW r*(Y r c*X c r)) := by
    simp only [Matrix.smul_apply,Matrix.add_apply,transpose_apply,smul_eq_mul,Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine sum_congr rfl fun r _ => sum_congr rfl fun c _ => by ring
  rw [this,sw]
  simp only [frob,faceProj,of_apply,Finset.mul_sum,← Finset.sum_add_distrib]
  refine sum_congr rfl fun r _ => sum_congr rfl fun c _ => by ring

/-- For symmetric coefficients the face pairing is the pairing with `faceProj`. -/
theorem faceFrob_symm {Y Y' : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ} (hY : Yᵀ=Y)
    (hY' : Y'ᵀ=Y') : faceFrob Y Y'=frob (faceProj Y) Y' := by
  rw [frob_faceProj hY,hY',← two_smul ℝ Y',smul_smul]; norm_num

theorem bMap_inner (a b : QSpace n M) : ⟪bMap a,bMap b⟫_ℝ=faceFrob (toMat a) (toMat b) := by
  rw [eu_inner]
  simp only [Fintype.sum_prod_type,Fin.sum_univ_two,bMap,euMap_apply,faceLin,LinearMap.coe_mk,AddHom.coe_mk,
    faceFrob,Finset.sum_add_distrib,toMat,Matrix.of_apply,faceLayer,Matrix.cons_val_zero,Matrix.cons_val_one,
    left,right]

/-- The symmetrization of coefficients. -/
def symMap : QSpace n M →L[ℝ] QSpace n M := (1/2:ℝ) • (ContinuousLinearMap.id ℝ _+tMap)

theorem toMat_symMap (v : QSpace n M) : toMat (symMap v)=(1/2:ℝ) • (toMat v+(toMat v)ᵀ) := rfl

theorem symMap_norm : ‖(symMap : QSpace n M →L[ℝ] QSpace n M)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  have e : symMap v=(1/2:ℝ) • (v+tMap v) := rfl
  rw [e,norm_smul,one_mul]
  calc ‖(1/2:ℝ)‖*‖v+tMap v‖ ≤ (1/2)*(‖v‖+‖tMap v‖) := by
        rw [Real.norm_eq_abs,abs_of_pos (by norm_num)]
        exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    _ = ‖v‖ := by rw [tMap_norm]; ring

theorem symMap_of_symm {v : QSpace n M} (hv : (toMat v)ᵀ=toMat v) : symMap v=v := by
  refine toMat_inj ?_
  rw [toMat_symMap,hv,← two_smul ℝ (toMat v),smul_smul]; norm_num

theorem symMap_tMap : (symMap (n:=n) (M:=M)).comp tMap=symMap := by
  ext1 v; refine toMat_inj ?_
  simp only [ContinuousLinearMap.comp_apply,toMat_symMap,toMat_tMap,transpose_transpose,add_comm]

theorem tMap_symMap : (tMap (n:=n) (M:=M)).comp symMap=symMap := by
  ext1 v; refine toMat_inj ?_
  simp only [ContinuousLinearMap.comp_apply,toMat_symMap,toMat_tMap,transpose_smul,transpose_add,
    transpose_transpose,add_comm]

/-- **`B_0`**, the face momentum derivative: the face rows of the
symmetrized coefficient, scaled by `√2`. -/
def bStab : QSpace n M →L[ℝ] EuclideanSpace ℝ (Fin 2 × Face M × SlabCoord (Site n M)) :=
  Real.sqrt 2 • bMap.comp symMap

/-- The face projection as an operator. -/
def faceMap : QSpace n M →L[ℝ] QSpace n M :=
  euMap (matLin { toFun := faceProj (n:=n) (M:=M)
                  map_add' := fun Y Y' => by ext a b; simp [faceProj,mul_add]
                  map_smul' := fun c Y => by ext a b; simp [faceProj]; ring })

theorem toMat_faceMap (v : QSpace n M) : toMat (faceMap v)=faceProj (toMat v) := rfl

/-- **`B_0^*B_0=2·faceProj`** on symmetric coefficients. -/
theorem bStab_adjoint {y : QSpace n M} (hy : (toMat y)ᵀ=toMat y) :
    ContinuousLinearMap.adjoint bStab (bStab y)=(2:ℝ) • faceMap y := by
  refine ext_inner_right ℝ fun w => ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [bStab,ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,real_inner_smul_left,
    real_inner_smul_right]
  rw [symMap_of_symm hy,bMap_inner,toMat_symMap,← frob_faceProj hy,eu_inner_mat,toMat_faceMap,← mul_assoc,
    Real.mul_self_sqrt zero_le_two]

/-- **`‖B_0S‖≤√2‖b S‖`** for `S` commuting with transposition. -/
theorem bStab_comp {S : QSpace n M →L[ℝ] QSpace n M} (hS : tMap.comp S=S.comp tMap) :
    ‖bStab.comp S‖ ≤ Real.sqrt 2*‖bMap.comp S‖ := by
  have c : symMap.comp S=S.comp symMap := by
    ext1 v
    have := congrArg (fun f : QSpace n M →L[ℝ] QSpace n M => f v) hS
    simp only [ContinuousLinearMap.comp_apply] at this
    simp only [symMap,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.id_apply,map_smul,map_add,this]
  have e : bStab.comp S=Real.sqrt 2 • (bMap.comp S).comp symMap := by
    rw [bStab,ContinuousLinearMap.smul_comp,ContinuousLinearMap.comp_assoc,c,ContinuousLinearMap.comp_assoc]
  rw [e,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  calc ‖(bMap.comp S).comp symMap‖ ≤ ‖bMap.comp S‖*‖(symMap : QSpace n M →L[ℝ] QSpace n M)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖bMap.comp S‖*1 := mul_le_mul_of_nonneg_left symMap_norm (norm_nonneg _)
    _ = ‖bMap.comp S‖ := mul_one _

end face

end
end SlabHeat3D.EulerSum
