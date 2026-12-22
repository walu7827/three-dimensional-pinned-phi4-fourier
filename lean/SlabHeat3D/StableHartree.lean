import SlabHeat3D.StableAssemble
import SlabHeat3D.FibreLink

/-! # M3, the proof of (stable): from exact to Hartree energy coordinates

Lemmas le:fibre, le:return-positive and le:inner-band are stated in the
Hartree energy coordinates `U=√H_*`, the equation of `u` in the exact
energy coordinates `R=√H_ex`. Paper (technical.tex): "Its coordinates can
be changed back to `H_*` with `o(1)` error since it carries only `nε²`."
The coefficient changes by the chart `𝓡=diag(A,1)`, `A=RU^{-1}`, with
`AU=R` and `RA-U=(H_ex-H_*)U^{-1}=O(ε)`.

The two-leg generator of the Hartree board is `C₂Y=D^TY+YD`,
`D=[[0,U],[-U,-F]]` (`twoLeg`), `F` the face friction. With
`𝓡D_U=D_R𝓡+E`, `E=[[0,0],[RA-U,0]]`, it is the chart of
`K_0Y-2·faceProj(Y)` up to `E^TY𝓡+𝓡^TYE` (`twoLeg_conj`).
-/

namespace SlabHeat3D.EulerSum
open Filter Topology Matrix Finset MeasureTheory Real
open scoped InnerProductSpace Matrix.Norms.L2Operator MatrixOrder
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-! ### A matrix identity -/

section ident
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `(D_U-F)^T𝓡^TY𝓡+𝓡^TY𝓡(D_U-F)=𝓡^T(D_R^TY+YD_R-(FY+YF))𝓡+E^TY𝓡+𝓡^TYE`
when `𝓡D_U=D_R𝓡+E`, `𝓡F=F𝓡=F`, `F^T=F`. -/
theorem twoLeg_conj (c GU GR F E Y : Matrix ι ι ℝ) (hcG : c*GU=GR*c+E) (hcF : c*F=F) (hFc : F*c=F)
    (hF : Fᵀ=F) :
    (GU-F)ᵀ*(cᵀ*Y*c)+cᵀ*Y*c*(GU-F)=cᵀ*(GRᵀ*Y+Y*GR-(F*Y+Y*F))*c+(Eᵀ*Y*c+cᵀ*Y*E) := by
  have t1 : GUᵀ*(cᵀ*Y*c)=cᵀ*(GRᵀ*Y)*c+Eᵀ*Y*c := by
    have h : GUᵀ*cᵀ=(GR*c+E)ᵀ := by rw [← hcG,transpose_mul]
    calc GUᵀ*(cᵀ*Y*c)=(GUᵀ*cᵀ)*Y*c := by simp only [Matrix.mul_assoc]
      _ = (GR*c+E)ᵀ*Y*c := by rw [h]
      _ = _ := by rw [transpose_add,transpose_mul]; simp only [Matrix.add_mul,Matrix.mul_assoc]
  have t2 : Fᵀ*(cᵀ*Y*c)=cᵀ*(F*Y)*c := by
    have h1 : Fᵀ*cᵀ=F := by rw [← transpose_mul,hcF,hF]
    have h2 : cᵀ*F=F := by
      calc cᵀ*F=cᵀ*Fᵀ := by rw [hF]
        _ = (F*c)ᵀ := by rw [transpose_mul]
        _ = F := by rw [hFc,hF]
    calc Fᵀ*(cᵀ*Y*c)=(Fᵀ*cᵀ)*Y*c := by simp only [Matrix.mul_assoc]
      _ = F*Y*c := by rw [h1]
      _ = (cᵀ*F)*Y*c := by rw [h2]
      _ = _ := by simp only [Matrix.mul_assoc]
  have t3 : cᵀ*Y*c*GU=cᵀ*(Y*GR)*c+cᵀ*Y*E := by
    rw [Matrix.mul_assoc (cᵀ*Y) c GU,hcG]; simp only [Matrix.mul_add,Matrix.mul_assoc]
  have t4 : cᵀ*Y*c*F=cᵀ*(Y*F)*c := by
    rw [Matrix.mul_assoc (cᵀ*Y) c F,hcF]; simp only [Matrix.mul_assoc,hFc]
  rw [transpose_sub,Matrix.sub_mul,Matrix.mul_sub,t1,t2,t3,t4]
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_sub,Matrix.sub_mul]
  abel

end ident

/-! ### The blocks -/

section blocks
variable {n M : ℕ} [NeZero M]

theorem mulVec_sq_le {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    (∑ i,(A *ᵥ x) i^2) ≤ ‖A‖^2*∑ i,x i^2 :=
  array192 (A:=A) le_rfl x

/-- `‖diag(A,1)‖≤1+‖A‖`. -/
theorem chartMat_norm (A : Matrix (Site n M) (Site n M) ℝ) : ‖chartMat A‖ ≤ 1+‖A‖ := by
  refine mat_norm_le_of _ (by positivity) fun x => ?_
  have e : chartMat A *ᵥ x=Sum.elim (A *ᵥ (x ∘ Sum.inl)) (x ∘ Sum.inr) := by
    simp [chartMat,fromBlocks_mulVec]
  rw [e,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,Function.comp]
  have q := mulVec_sq_le A (x ∘ Sum.inl)
  simp only [Function.comp] at q
  have a0 : 0 ≤ ‖A‖ := norm_nonneg _
  have s1 : 0 ≤ ∑ i,x (Sum.inl i)^2 := sum_nonneg fun i _ => sq_nonneg _
  have s2 : 0 ≤ ∑ i,x (Sum.inr i)^2 := sum_nonneg fun i _ => sq_nonneg _
  nlinarith

/-- `‖[[0,0],[Δ,0]]‖≤‖Δ‖`. -/
theorem lowBlock_norm (Δ : Matrix (Site n M) (Site n M) ℝ) :
    ‖(fromBlocks 0 0 Δ 0 : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)‖ ≤ ‖Δ‖ := by
  refine mat_norm_le_of _ (norm_nonneg _) fun x => ?_
  have e : (fromBlocks 0 0 Δ 0 : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) *ᵥ x=
      Sum.elim (0 : Site n M → ℝ) (Δ *ᵥ (x ∘ Sum.inl)) := by
    simp [fromBlocks_mulVec]
  rw [e,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,Function.comp]
  have q := mulVec_sq_le Δ (x ∘ Sum.inl)
  simp only [Function.comp] at q
  have s2 : 0 ≤ ∑ i,x (Sum.inr i)^2 := sum_nonneg fun i _ => sq_nonneg _
  have : (∑ i : Site n M,(0:ℝ)^2)=0 := by simp
  rw [this,zero_add]
  nlinarith [sq_nonneg ‖Δ‖]

/-- The drift of the Hartree board: `D_U=D_R-F`, `F=diag(faceW)`. -/
theorem drift_split (U : Matrix (Site n M) (Site n M) ℝ) :
    energyDriftMatrix U=flowGen U-diagonal (faceW (n:=n) (M:=M)) := by
  ext i j
  cases i <;> cases j <;> simp [energyDriftMatrix,flowGen,diagonal,faceW,friction] <;> split_ifs <;> simp_all

theorem chart_face (A : Matrix (Site n M) (Site n M) ℝ) :
    chartMat A*diagonal (faceW (n:=n) (M:=M))=diagonal faceW ∧
      diagonal (faceW (n:=n) (M:=M))*chartMat A=diagonal faceW := by
  constructor
  · ext i j; rw [mul_diagonal]
    cases i <;> cases j <;> simp [chartMat,diagonal,faceW,Matrix.one_apply] <;> split_ifs <;> simp_all
  · ext i j; rw [diagonal_mul]
    cases i <;> cases j <;> simp [chartMat,diagonal,faceW,Matrix.one_apply] <;> split_ifs <;> simp_all

theorem face_twice (Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) :
    diagonal (faceW (n:=n) (M:=M))*Y+Y*diagonal faceW=(2:ℝ) • faceProj Y := by
  ext a b
  rw [Matrix.add_apply,diagonal_mul,mul_diagonal,smul_apply,smul_eq_mul]
  simp only [faceProj,of_apply]; ring

/-- `𝓡D_U=D_R𝓡+[[0,0],[RA-U,0]]` when `AU=R`. -/
theorem chart_flow {A U R : Matrix (Site n M) (Site n M) ℝ} (hAU : A*U=R) :
    chartMat A*flowGen U=flowGen R*chartMat A+fromBlocks 0 0 (R*A-U) 0 := by
  simp only [chartMat,flowGen,fromBlocks_multiply,fromBlocks_add]
  congr 1 <;> simp [hAU] <;> abel

/-- **`C₂` in Hartree coordinates**: with `𝓡=diag(A,1)`, `AU=R`, `R,U`
symmetric, `C₂(𝓡^TY𝓡)=𝓡^T(K_0Y-2·faceProj Y)𝓡+E^TY𝓡+𝓡^TYE`. -/
theorem twoLeg_chart {A U R : Matrix (Site n M) (Site n M) ℝ} (hAU : A*U=R)
    (Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) :
    twoLeg U ((chartMat A)ᵀ*Y*chartMat A)=
      (chartMat A)ᵀ*(liouv R Y-(2:ℝ) • faceProj Y)*chartMat A+
        ((fromBlocks 0 0 (R*A-U) 0)ᵀ*Y*chartMat A+(chartMat A)ᵀ*Y*fromBlocks 0 0 (R*A-U) 0) := by
  unfold twoLeg
  rw [drift_split,← face_twice]
  exact twoLeg_conj _ _ _ _ _ Y (chart_flow hAU) (chart_face A).1 (chart_face A).2
    (diagonal_transpose _)

/-- **The bound**: `‖C₂(𝓡^TY𝓡)‖≤(1+‖A‖)²(‖K_0Y‖+2‖faceProj Y‖)+2(1+‖A‖)‖RA-U‖‖Y‖`. -/
theorem twoLeg_chart_bound {A U R : Matrix (Site n M) (Site n M) ℝ} (hAU : A*U=R)
    (Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) :
    hsN (twoLeg U ((chartMat A)ᵀ*Y*chartMat A)) ≤
      (1+‖A‖)^2*(hsN (liouv R Y)+2*hsN (faceProj Y))+2*((1+‖A‖)*‖R*A-U‖*hsN Y) := by
  rw [twoLeg_chart hAU]
  set c := chartMat A
  set E : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ := fromBlocks 0 0 (R*A-U) 0
  have hc : ‖c‖ ≤ 1+‖A‖ := chartMat_norm A
  have hcT : ‖cᵀ‖ ≤ 1+‖A‖ := by rw [transpose_norm192]; exact hc
  have hE : ‖E‖ ≤ ‖R*A-U‖ := lowBlock_norm _
  have hET : ‖Eᵀ‖ ≤ ‖R*A-U‖ := by rw [transpose_norm192]; exact hE
  have a0 : 0 ≤ 1+‖A‖ := by positivity
  have conj (X : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) :
      hsN (cᵀ*X*c) ≤ (1+‖A‖)^2*hsN X := by
    calc hsN (cᵀ*X*c) ≤ hsN (cᵀ*X)*‖c‖ := hsN_mul_right _ _
      _ ≤ (‖cᵀ‖*hsN X)*‖c‖ := mul_le_mul_of_nonneg_right (hsN_mul_left _ _) (norm_nonneg _)
      _ ≤ ((1+‖A‖)*hsN X)*(1+‖A‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hcT (hsN_nonneg _)) hc (norm_nonneg _) (mul_nonneg a0 (hsN_nonneg _))
      _ = _ := by ring
  have m1 : hsN (Eᵀ*Y*c) ≤ (1+‖A‖)*‖R*A-U‖*hsN Y := by
    calc hsN (Eᵀ*Y*c) ≤ hsN (Eᵀ*Y)*‖c‖ := hsN_mul_right _ _
      _ ≤ (‖Eᵀ‖*hsN Y)*‖c‖ := mul_le_mul_of_nonneg_right (hsN_mul_left _ _) (norm_nonneg _)
      _ ≤ (‖R*A-U‖*hsN Y)*(1+‖A‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hET (hsN_nonneg _)) hc (norm_nonneg _)
          (mul_nonneg (norm_nonneg _) (hsN_nonneg _))
      _ = _ := by ring
  have m2 : hsN (cᵀ*Y*E) ≤ (1+‖A‖)*‖R*A-U‖*hsN Y := by
    calc hsN (cᵀ*Y*E) ≤ hsN (cᵀ*Y)*‖E‖ := hsN_mul_right _ _
      _ ≤ (‖cᵀ‖*hsN Y)*‖E‖ := mul_le_mul_of_nonneg_right (hsN_mul_left _ _) (norm_nonneg _)
      _ ≤ ((1+‖A‖)*hsN Y)*‖R*A-U‖ :=
        mul_le_mul (mul_le_mul_of_nonneg_right hcT (hsN_nonneg _)) hE (norm_nonneg _) (mul_nonneg a0 (hsN_nonneg _))
      _ = _ := by ring
  have l : hsN (liouv R Y-(2:ℝ) • faceProj Y) ≤ hsN (liouv R Y)+2*hsN (faceProj Y) := by
    refine (hsN_sub _ _).trans ?_
    rw [hsN_smul,abs_of_pos two_pos]
  calc _ ≤ hsN (cᵀ*(liouv R Y-(2:ℝ) • faceProj Y)*c)+(hsN (Eᵀ*Y*c)+hsN (cᵀ*Y*E)) :=
        (hsN_add _ _).trans (add_le_add le_rfl (hsN_add _ _))
    _ ≤ (1+‖A‖)^2*(hsN (liouv R Y)+2*hsN (faceProj Y))+((1+‖A‖)*‖R*A-U‖*hsN Y+(1+‖A‖)*‖R*A-U‖*hsN Y) :=
        add_le_add ((conj _).trans (mul_le_mul_of_nonneg_left l (by positivity))) (add_le_add m1 m2)
    _ = _ := by ring

end blocks

/-! ### The exact and the Hartree stiffness -/

section roots
variable {n M : ℕ} [NeZero M] {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<(1:ℝ)^4)

/-- The constant of `‖H_ex-H_*‖≤εD`. -/
def hexD : ℝ := 2*n3W 1 1*stiffW 1 1+3

theorem hexD_nonneg : 0 ≤ hexD := by
  have n30 : 0 ≤ n3W 1 1 := by
    unfold n3W; have := slab_green_bound_pos (ν:=1) (g:=1) one_pos zero_le_one; positivity
  have s0 : 0 ≤ stiffW 1 1 := by unfold stiffW; positivity
  unfold hexD; positivity

/-- **`‖H_ex-H_*‖≤εD`.** -/
theorem exact_hartree_diff (hsm : ε*n3W 1 1 ≤ 1/2) :
    ‖exactStiffness n M 1 1 ε-physicalHartree n M one_pos zero_le_one hε hs‖ ≤ ε*hexD := by
  set Hx := exactStiffness n M 1 1 ε
  set Kh := physicalHartree n M one_pos zero_le_one hε hs
  set O := hartreeMatrix 1 1 0 (0 : Field n M)
  have d1 := exact_open_norm (n:=n) (M:=M) one_pos hε hsm
  have d2 : ‖Kh-O‖ ≤ 3*ε*(1/(1:ℝ)^2) := shift205 one_pos hε hs
  have : Hx-Kh=(Hx-O)-(Kh-O) := by abel
  rw [this]
  refine (norm_sub_le _ _).trans ?_
  unfold hexD; norm_num at d2 ⊢; nlinarith

/-- The chart `A=RU^{-1}`. -/
def chartA : Matrix (Site n M) (Site n M) ℝ :=
  energyRoot n M ε*(hartreeEnergyRoot n M one_pos zero_le_one hε hs)⁻¹

theorem toHartree_eq (Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) :
    toHartree hε hs Y=(chartMat (chartA hε hs))ᵀ*Y*chartMat (chartA hε hs) := rfl

/-- `AU=R`. -/
theorem chartA_mul : chartA (n:=n) (M:=M) hε hs*hartreeEnergyRoot n M one_pos zero_le_one hε hs=energyRoot n M ε := by
  unfold chartA
  rw [Matrix.mul_assoc,(physical_energy_root_inverse (n:=n) (M:=M) one_pos zero_le_one hε hs).1,Matrix.mul_one]

/-- `RA-U=(H_ex-H_*)U^{-1}`, so `‖RA-U‖≤εD`. -/
theorem chartA_defect (hsm : ε*n3W 1 1 ≤ 1/2) :
    ‖energyRoot n M ε*chartA hε hs-hartreeEnergyRoot n M one_pos zero_le_one hε hs‖ ≤ ε*hexD := by
  set U := hartreeEnergyRoot n M one_pos zero_le_one hε hs
  have e : energyRoot n M ε*chartA hε hs-U=
      (exactStiffness n M 1 1 ε-physicalHartree n M one_pos zero_le_one hε hs)*U⁻¹ := by
    have h1 : energyRoot n M ε*chartA hε hs=exactStiffness n M 1 1 ε*U⁻¹ := by
      unfold chartA; rw [← Matrix.mul_assoc,energyRoot_mul_self hε]
    have h2 : U=physicalHartree n M one_pos zero_le_one hε hs*U⁻¹ := by
      rw [← physical_energy_root_square one_pos zero_le_one hε hs,Matrix.mul_assoc,
        (physical_energy_root_inverse (n:=n) (M:=M) one_pos zero_le_one hε hs).2.1,Matrix.mul_one]
    rw [h1,Matrix.sub_mul]; congr 1
  rw [e]
  calc _ ≤ ‖exactStiffness n M 1 1 ε-physicalHartree n M one_pos zero_le_one hε hs‖*‖U⁻¹‖ := l2_opNorm_mul _ _
    _ ≤ (ε*hexD)*1 := mul_le_mul (exact_hartree_diff hε hs hsm) (hartree_inv_norm hε hs) (norm_nonneg _)
        (mul_nonneg hε hexD_nonneg)
    _ = _ := mul_one _

/-- `‖A‖²≤2W`. -/
theorem chartA_norm (hsm : ε*n3W 1 1 ≤ 1/2) : ‖chartA (n:=n) (M:=M) hε hs‖^2 ≤ 2*stiffW 1 1 := by
  have h1 : ‖chartA (n:=n) (M:=M) hε hs‖ ≤ ‖energyRoot n M ε‖ := by
    calc ‖chartA (n:=n) (M:=M) hε hs‖ ≤ ‖energyRoot n M ε‖*‖(hartreeEnergyRoot n M one_pos zero_le_one hε hs)⁻¹‖ :=
          l2_opNorm_mul _ _
      _ ≤ ‖energyRoot n M ε‖*1 := mul_le_mul_of_nonneg_left (hartree_inv_norm hε hs) (norm_nonneg _)
      _ = _ := mul_one _
  exact le_trans (pow_le_pow_left₀ (norm_nonneg _) h1 2) (root_norm_sq hε hsm)

/-- **`C₂` of the Hartree coefficient**: `‖C₂ Y_*‖≤(1+‖A‖)²(‖K_0y‖+2‖faceProj y‖)+2(1+‖A‖)εD‖y‖`. -/
theorem twoLeg_hartree (hsm : ε*n3W 1 1 ≤ 1/2) (y : QSpace n M) :
    hsN (twoLeg (hartreeEnergyRoot n M one_pos zero_le_one hε hs) (toHartree hε hs (toMat y))) ≤
      (1+‖chartA (n:=n) (M:=M) hε hs‖)^2*(‖kMap (energyRoot n M ε) y‖+2*‖faceMap y‖)+
        2*((1+‖chartA (n:=n) (M:=M) hε hs‖)*(ε*hexD)*‖y‖) := by
  rw [toHartree_eq]
  refine (twoLeg_chart_bound (chartA_mul hε hs) _).trans ?_
  have k : hsN (liouv (energyRoot n M ε) (toMat y))=‖kMap (energyRoot n M ε) y‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (kMap (energyRoot n M ε) y)),eu_norm_mat,
      Real.sqrt_sq (hsN_nonneg _)]; rfl
  have f : hsN (faceProj (toMat y))=‖faceMap y‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (faceMap y)),eu_norm_mat,Real.sqrt_sq (hsN_nonneg _)]; rfl
  have yy : hsN (toMat y)=‖y‖ := by
    rw [← Real.sqrt_sq (norm_nonneg y),eu_norm_mat,Real.sqrt_sq (hsN_nonneg _)]
  rw [k,f,yy]
  have a0 : 0 ≤ 1+‖chartA (n:=n) (M:=M) hε hs‖ := by positivity
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (chartA_defect hε hs hsm) a0) (norm_nonneg _)

/-- `‖Y_*‖≤(1+‖A‖²)‖y‖`. -/
theorem hartree_coeff_norm (y : QSpace n M) :
    hsN (toHartree hε hs (toMat y)) ≤ (1+‖chartA (n:=n) (M:=M) hε hs‖^2)*‖y‖ := by
  have hc := chart_frob (chartA (n:=n) (M:=M) hε hs) (toMat y)
  rw [qcs_norm] at hc
  have : quadraticCoeffSq (toHartree hε hs (toMat y))=hsN (toHartree hε hs (toMat y))^2 := by
    rw [hsN_sq]; rfl
  rw [← toHartree_eq,this] at hc
  have h2 : hsN (toHartree hε hs (toMat y))^2 ≤ ((1+‖chartA (n:=n) (M:=M) hε hs‖^2)*‖y‖)^2 := by
    rw [mul_pow]; exact hc
  exact (pow_le_pow_iff_left₀ (hsN_nonneg _) (by positivity) two_ne_zero).mp h2

end roots

/-! ### Transverse translation invariance of the Hartree coefficient -/

section transl
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem cfc_sqrt_perm (B : Matrix ι ι ℝ) (σ : ι ≃ ι) (h : ∀ i j,B (σ i) (σ j)=B i j) (i j : ι) :
    cfc Real.sqrt B (σ i) (σ j)=cfc Real.sqrt B i j := by
  let P : Matrix ι ι ℝ := σ.toPEquiv.toMatrix
  have hc : Commute B P := by
    show _*P=P*_
    rw [PEquiv.mul_toMatrix_toPEquiv,PEquiv.toMatrix_toPEquiv_mul]
    ext a b
    simp only [submatrix_apply,id]
    have := h a (σ.symm b)
    rw [Equiv.apply_symm_apply] at this; exact this.symm
  have hr := (Commute.cfc_real hc Real.sqrt).eq
  rw [PEquiv.mul_toMatrix_toPEquiv,PEquiv.toMatrix_toPEquiv_mul] at hr
  have := congrFun (congrFun hr i) (σ j)
  simp only [submatrix_apply,id,Equiv.symm_apply_apply] at this
  exact this.symm

theorem inv_perm (B : Matrix ι ι ℝ) (σ : ι ≃ ι) (h : ∀ i j,B (σ i) (σ j)=B i j) (i j : ι) :
    B⁻¹ (σ i) (σ j)=B⁻¹ i j := by
  have hs : B.submatrix σ σ=B := by ext x y; exact h x y
  have := Matrix.inv_submatrix_equiv B σ σ
  rw [hs] at this
  have h2 := congrFun (congrFun this i) j
  rw [Matrix.submatrix_apply] at h2
  exact h2.symm

theorem mul_perm (A B : Matrix ι ι ℝ) (σ : ι ≃ ι) (hA : ∀ i j,A (σ i) (σ j)=A i j)
    (hB : ∀ i j,B (σ i) (σ j)=B i j) (i j : ι) : (A*B) (σ i) (σ j)=(A*B) i j := by
  rw [mul_apply,mul_apply,← Equiv.sum_comp σ (fun k => A (σ i) k*B k (σ j))]
  simp only [hA,hB]

theorem conj_perm (c Y : Matrix ι ι ℝ) (σ : ι ≃ ι) (hc : ∀ i j,c (σ i) (σ j)=c i j)
    (hY : ∀ i j,Y (σ i) (σ j)=Y i j) (i j : ι) : (cᵀ*Y*c) (σ i) (σ j)=(cᵀ*Y*c) i j :=
  mul_perm _ _ σ (mul_perm _ _ σ (fun a b => hc b a) hY) hc i j

end transl

section transl2
variable {n M : ℕ} [NeZero M] {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<(1:ℝ)^4)

theorem hartree_transl (c : Face M) (i j : Site n M) :
    physicalHartree n M one_pos zero_le_one hε hs (translSite c i) (translSite c j)=
      physicalHartree n M one_pos zero_le_one hε hs i j := by
  have hv : hartreeProfile n M one_pos zero_le_one hε hs ∘ transverseTranslate c=
      hartreeProfile n M one_pos zero_le_one hε hs :=
    funext fun k => physical_hartree_transverse_translation one_pos zero_le_one hε hs c k
  have h := hartree_matrix_translate 1 1 ε (hartreeProfile n M one_pos zero_le_one hε hs) c
  rw [hv] at h
  have := congrFun (congrFun h i) j
  simp only [submatrix_apply] at this
  exact this.symm

set_option maxHeartbeats 1500000 in
theorem hroot_cfc : hartreeEnergyRoot n M one_pos zero_le_one hε hs=cfc Real.sqrt (physicalHartree n M one_pos zero_le_one hε hs) := by
  unfold hartreeEnergyRoot
  rw [CFC.sqrt_eq_real_sqrt _ (physical_Hartree_posDef one_pos zero_le_one hε hs).posSemidef.nonneg,
    cfcₙ_eq_cfc (hf0:=Real.sqrt_zero)]

theorem hroot_transl (c : Face M) (i j : Site n M) :
    hartreeEnergyRoot n M one_pos zero_le_one hε hs (translSite c i) (translSite c j)=
      hartreeEnergyRoot n M one_pos zero_le_one hε hs i j := by
  rw [hroot_cfc hε hs]; exact cfc_sqrt_perm _ (translSite c) (hartree_transl hε hs c) i j

theorem chartA_transl (c : Face M) (i j : Site n M) :
    chartA (n:=n) (M:=M) hε hs (translSite c i) (translSite c j)=chartA (n:=n) (M:=M) hε hs i j :=
  mul_perm _ _ _ (energyRoot_site_perm (translSite c) (gibbs_transl_perm one_pos zero_le_one hε c))
    (inv_perm _ _ (hroot_transl hε hs c)) i j

theorem chartMat_perm (A : Matrix (Site n M) (Site n M) ℝ) (σ : Site n M ≃ Site n M)
    (hA : ∀ i j,A (σ i) (σ j)=A i j) (x y : SlabCoord (Site n M)) :
    chartMat A (coordPerm σ x) (coordPerm σ y)=chartMat A x y := by
  cases x <;> cases y <;> simp [chartMat,coordPerm,hA,Matrix.one_apply]

theorem shiftC_eq (a : Face M) (x : SlabCoord (Site n M)) : shiftC a x=coordPerm (translSite a) x := by
  cases x <;> simp [shiftC,coordPerm,Prod.ext_iff]

theorem sector_transl {Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ} (hY : SectorSym Y)
    (c : Face M) (x y : SlabCoord (Site n M)) :
    Y (coordPerm (translSite c) x) (coordPerm (translSite c) y)=Y x y := by
  have := congrFun (congrFun (hY.2.1 c) (coordPerm (translSite c) x)) (coordPerm (translSite c) y)
  simp only [submatrix_apply,Equiv.symm_apply_apply] at this
  exact this.symm

/-- The Hartree coefficient of a sector vector is symmetric. -/
theorem hartree_coeff_symm {y : QSpace n M} (hy : y ∈ secSub (n:=n) (M:=M)) :
    (toHartree hε hs (toMat y))ᵀ=toHartree hε hs (toMat y) := by
  have h : (toMat y)ᵀ=toMat y := hy.1
  rw [toHartree_eq,transpose_mul,transpose_mul,transpose_transpose,h,Matrix.mul_assoc]

/-- The Hartree coefficient of a sector vector is transversely translation
invariant. -/
theorem hartree_coeff_shift {y : QSpace n M} (hy : y ∈ secSub (n:=n) (M:=M)) (a : Face M)
    (x z : SlabCoord (Site n M)) :
    toHartree hε hs (toMat y) (shiftC a x) (shiftC a z)=toHartree hε hs (toMat y) x z := by
  rw [shiftC_eq,shiftC_eq,toHartree_eq]
  exact conj_perm _ _ (coordPerm (translSite a)) (chartMat_perm _ _ (chartA_transl hε hs a))
    (sector_transl hy a) x z

end transl2

/-! ### The return term in Hartree coordinates -/

section ret
variable {n M : ℕ} [NeZero M] {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<(1:ℝ)^4)

/-- `√‖D_nY‖²≤C_r√‖Y‖²` from the bound of le:return-tail tested on `D_nY`. -/
theorem sqrt_dn_le {Cr : ℝ} (Cr0 : 0<Cr) (Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)
    (r : |quadraticTensorPair (physicalFourthReturn one_pos zero_le_one hε hs Y)
      (physicalFourthReturn one_pos (by norm_num : (0:ℝ) ≤ 1) hε hs Y)| ≤
      Cr*(quadraticTensorNorm (physicalFourthReturn one_pos zero_le_one hε hs Y)*quadraticTensorNorm Y)) :
    Real.sqrt (quadraticCoeffSq (physicalFourthReturn one_pos zero_le_one hε hs Y)) ≤
      Cr*Real.sqrt (quadraticCoeffSq Y) := by
  set D := physicalFourthReturn one_pos zero_le_one hε hs Y
  have q0 : 0 ≤ quadraticCoeffSq D := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hq : Real.sqrt (quadraticCoeffSq D)*Real.sqrt (quadraticCoeffSq D)=quadraticCoeffSq D :=
    Real.mul_self_sqrt q0
  have e2 : (∑ a,∑ b,D a b*D a b)=quadraticCoeffSq D := by simp only [quadraticCoeffSq,sq]
  have pr : quadraticTensorPair D (physicalFourthReturn one_pos (by norm_num : (0:ℝ) ≤ 1) hε hs Y)=
      2*quadraticCoeffSq D := by
    show (Nat.factorial 2 : ℝ)*∑ a,∑ b,D a b*D a b=_
    rw [e2]; norm_num
  rw [pr] at r
  set sD := Real.sqrt (quadraticCoeffSq D)
  set sY := Real.sqrt (quadraticCoeffSq Y)
  have sD0 : 0 ≤ sD := Real.sqrt_nonneg _
  have sY0 : 0 ≤ sY := Real.sqrt_nonneg _
  have tn : quadraticTensorNorm D*quadraticTensorNorm Y=2*(sD*sY) := by
    simp only [quadraticTensorNorm,Real.sqrt_mul (Nat.cast_nonneg _),sD,sY]
    have : Real.sqrt ((Nat.factorial 2 : ℕ):ℝ)*Real.sqrt ((Nat.factorial 2 : ℕ):ℝ)=2 := by
      rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]; norm_num
    calc _ = (Real.sqrt ((Nat.factorial 2 : ℕ):ℝ)*Real.sqrt ((Nat.factorial 2 : ℕ):ℝ))*
        (Real.sqrt (quadraticCoeffSq D)*Real.sqrt (quadraticCoeffSq Y)) := by ring
      _ = _ := by rw [this]
  rw [tn,abs_of_nonneg (by positivity)] at r
  rcases sD0.lt_or_eq with h | h
  · have : sD*sD ≤ sD*(Cr*sY) := by rw [hq]; nlinarith
    exact le_of_mul_le_mul_left this h
  · rw [← h]; positivity

/-- **The return in Hartree coordinates**: `2⟨y,d⟩=∫_0^n⟨Y_*,e^{tC₂}Y_*⟩dt+O(ε)‖y‖²`
for a sector vector `y`, `Y_*` its Hartree coefficient. -/
theorem return_exact {A : ℝ} (hA : 0 ≤ A) : ∃ ε1>0,∃ Q : ℝ,0 ≤ Q ∧ ∀ (n M : ℕ) [NeZero M],(n:ℝ) ≤ A*M →
    ∀ {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<(1:ℝ)^4),ε ≤ ε1 → ∀ y : QSpace n M,y ∈ secSub (n:=n) (M:=M) →
      |2*⟪y,dVec (n:=n) (M:=M) hε hs y⟫_ℝ-∫ t in (0:ℝ)..n,boardForm (hartreeEnergyRoot n M one_pos zero_le_one hε hs) t
          (toHartree hε hs (toMat y)) (toHartree hε hs (toMat y))| ≤ ε*(Q*‖y‖^2) := by
  obtain ⟨E,Cr,E0,-,Cr0,hr⟩ := slab_return_bound one_pos hA
  set K := Real.exp (2*gradeExponent 1 1*((2:ℕ)+1:ℝ)^4)
  have K0 : 0<K := Real.exp_pos _
  have n30 : 0 ≤ n3W 1 1 := by
    unfold n3W; have := slab_green_bound_pos (ν:=1) (g:=1) one_pos zero_le_one; positivity
  have s0 : 0 ≤ stiffW 1 1 := by unfold stiffW; positivity
  refine ⟨min E (min (1/(2*n3W 1 1+1)) (1/(10*K))),lt_min E0 (lt_min (by positivity) (by positivity)),
    2*K*Cr*(1+2*stiffW 1 1)^2,by positivity,fun n M _ hnM ε hε hs hε1 y hy => ?_⟩
  have hεE : ε ≤ E := hε1.trans (min_le_left _ _)
  have hsm : ε*n3W 1 1 ≤ 1/2 := by
    have : ε ≤ 1/(2*n3W 1 1+1) := hε1.trans ((min_le_right _ _).trans (min_le_left _ _))
    calc ε*n3W 1 1 ≤ 1/(2*n3W 1 1+1)*n3W 1 1 := mul_le_mul_of_nonneg_right this n30
      _ ≤ 1/2 := by rw [div_mul_eq_mul_div,one_mul,div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have small : ε*K ≤ 1/10 := by
    have : ε ≤ 1/(10*K) := hε1.trans ((min_le_right _ _).trans (min_le_right _ _))
    calc ε*K ≤ 1/(10*K)*K := mul_le_mul_of_nonneg_right this K0.le
      _ = 1/10 := by field_simp
  set C := toHartree hε hs (toMat y)
  set D := physicalFourthReturn one_pos zero_le_one hε hs C
  have hCs : Cᵀ=C := hartree_coeff_symm hε hs hy
  have hCs' : ∀ a b,C a b=C b a := fun a b => by
    have := congrFun (congrFun hCs b) a; rw [transpose_apply] at this; exact this
  have hDs : ∀ a b,D a b=D b a := physical_fourth_return_symmetric one_pos zero_le_one hε hs C
  have hD : Dᵀ=D := by ext a b; exact hDs b a
  have g := o2_gram (n:=n) (M:=M) one_pos zero_le_one hε hs (Cexp:=2*gradeExponent 1 1) le_rfl small hCs hD
  have e1 : 2*⟪y,dVec (n:=n) (M:=M) hε hs y⟫_ℝ=∫ x,physicalO2 one_pos zero_le_one hε hs C x*
      physicalO2 one_pos zero_le_one hε hs D x ∂gibbs n M 1 1 ε := by
    rw [dVec_return hε hs hy,← real_trial_inner one_pos zero_le_one hε (physicalO2_temperate one_pos zero_le_one hε hs C)
      (physicalO2_temperate one_pos zero_le_one hε hs D)]
    have : ⟪phiMap (n:=n) (M:=M) hε hs y,psiMap (n:=n) (M:=M) hε hs y⟫_ℝ=
        ⟪realTrial one_pos zero_le_one hε (physicalO2_temperate one_pos zero_le_one hε hs C),
          realTrial one_pos zero_le_one hε (physicalO2_temperate one_pos zero_le_one hε hs D)⟫_ℝ := rfl
    rw [this]; ring
  have e2 : 2*∑ a,∑ b,C a b*D a b=∫ t in (0:ℝ)..n,boardForm (hartreeEnergyRoot n M one_pos zero_le_one hε hs) t C C := by
    have := physical_fourth_return_pairing one_pos zero_le_one hε hs C C hCs'
    unfold boardForm
    rw [← this]
    show _=(Nat.factorial 2 : ℝ)*∑ a,∑ b,C a b*D a b
    norm_num
  have hsD := sqrt_dn_le hε hs Cr0 C (hr n M hnM ε hε hεE hs D C hDs)
  have hC : Real.sqrt (quadraticCoeffSq C) ≤ (1+2*stiffW 1 1)*‖y‖ := by
    have h1 := hartree_coeff_norm hε hs y
    have h2 := chartA_norm (n:=n) (M:=M) hε hs hsm
    have : Real.sqrt (quadraticCoeffSq C)=hsN C := rfl
    rw [this]
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  rw [e1,← e2]
  set sC := Real.sqrt (quadraticCoeffSq C)
  set sD := Real.sqrt (quadraticCoeffSq D)
  have sC0 : 0 ≤ sC := Real.sqrt_nonneg _
  have sD0 : 0 ≤ sD := Real.sqrt_nonneg _
  calc _ ≤ 2*(ε*K)*sC*sD := g
    _ ≤ 2*(ε*K)*sC*(Cr*sC) := mul_le_mul_of_nonneg_left hsD (by positivity)
    _ = 2*(ε*K)*Cr*(sC*sC) := by ring
    _ ≤ 2*(ε*K)*Cr*(((1+2*stiffW 1 1)*‖y‖)*((1+2*stiffW 1 1)*‖y‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hC hC sC0 (by positivity)) (by positivity)
    _ = ε*(2*K*Cr*(1+2*stiffW 1 1)^2*‖y‖^2) := by ring

end ret

/-- `‖faceProj y‖≤‖B_0y‖`: `B_0^*B_0=2·faceProj` and `‖B_0‖≤2`. -/
theorem faceMap_le {n M : ℕ} [NeZero M] {y : QSpace n M} (hy : (toMat y)ᵀ=toMat y) :
    ‖faceMap y‖ ≤ ‖bStab (n:=n) (M:=M) y‖ := by
  have h := bStab_adjoint hy
  have b : ‖ContinuousLinearMap.adjoint (bStab (n:=n) (M:=M)) (bStab y)‖ ≤ 2*‖bStab (n:=n) (M:=M) y‖ := by
    calc _ ≤ ‖ContinuousLinearMap.adjoint (bStab (n:=n) (M:=M))‖*‖bStab (n:=n) (M:=M) y‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ 2*‖bStab (n:=n) (M:=M) y‖ := by
          rw [LinearIsometryEquiv.norm_map]; exact mul_le_mul_of_nonneg_right bStab_norm (norm_nonneg _)
  rw [h,norm_smul] at b
  have t : ‖(2:ℝ)‖=2 := by norm_num
  rw [t] at b
  linarith

/-! ### `liminf⟨y,d⟩≥0` along the sequence -/

section seqret
variable {m n : ℕ → ℕ} [∀ j,NeZero (m j)] {ε : ℕ → ℝ} (hε : ∀ k,0≤ε k) (hs : ∀ k,3*ε k<(1:ℝ)^4)

/-- **The first statement of le:return-positive in exact coordinates**: along
the sequence, `⟨y,d⟩≥-δ` eventually, once `K_0y→0`, `B_0y→0` and `ε→0`. -/
theorem exact_ret (hm : Tendsto m atTop atTop) (hn : Tendsto n atTop atTop) {A : ℝ} (hA : 0 ≤ A)
    (hnM : ∀ k,(n k:ℝ) ≤ A*m (n k)) (hε0 : Tendsto ε atTop (𝓝 0))
    (y : ∀ k,QSpace (n k) (m (n k))) (hy : ∀ k,‖y k‖=1) (hys : ∀ k,y k ∈ secSub (n:=n k) (M:=m (n k)))
    (hK : Tendsto (fun k => ‖kMap (energyRoot (n k) (m (n k)) (ε k)) (y k)‖) atTop (𝓝 0))
    (hB : Tendsto (fun k => ‖bStab (n:=n k) (M:=m (n k)) (y k)‖) atTop (𝓝 0)) :
    ∀ δ>0,∀ᶠ k in atTop,-δ ≤ ⟪y k,dVec (n:=n k) (M:=m (n k)) (hε k) (hs k) (y k)⟫_ℝ := by
  intro δ hδ
  obtain ⟨ε1,ε10,Q,Q0,hQ⟩ := return_exact hA
  have n30 : 0 ≤ n3W 1 1 := by
    unfold n3W; have := slab_green_bound_pos (ν:=1) (g:=1) one_pos zero_le_one; positivity
  have s0 : 0 ≤ stiffW 1 1 := by unfold stiffW; positivity
  set L := 2*(1+2*stiffW 1 1)
  obtain ⟨e,e0,τ,τ0,ev⟩ := return_nonneg (m:=m) one_pos hm hA (b:=1+2*stiffW 1 1) (by positivity) hδ
  have ev' := hn.eventually ev
  have hT : Tendsto (fun k => L*(‖kMap (energyRoot (n k) (m (n k)) (ε k)) (y k)‖+2*‖bStab (n:=n k) (M:=m (n k)) (y k)‖)+
      2*(L*(ε k*hexD))) atTop (𝓝 0) := by
    have := ((hK.add (hB.const_mul 2)).const_mul L).add (((hε0.mul_const hexD).const_mul L).const_mul 2)
    simpa using this
  have hεQ : Tendsto (fun k => ε k*Q) atTop (𝓝 0) := by simpa using hε0.mul_const Q
  have small : ∀ᶠ k in atTop,ε k ≤ min (min ε1 e) (1/(2*n3W 1 1+1)) :=
    hε0.eventually (Iic_mem_nhds (by positivity))
  filter_upwards [ev',small,hT.eventually (Iio_mem_nhds τ0),hεQ.eventually (Iio_mem_nhds hδ)] with k h1 h2 h3 h4
  have hεk1 : ε k ≤ ε1 := h2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεke : ε k ≤ e := h2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hsm : ε k*n3W 1 1 ≤ 1/2 := by
    have : ε k ≤ 1/(2*n3W 1 1+1) := h2.trans (min_le_right _ _)
    calc ε k*n3W 1 1 ≤ 1/(2*n3W 1 1+1)*n3W 1 1 := mul_le_mul_of_nonneg_right this n30
      _ ≤ 1/2 := by rw [div_mul_eq_mul_div,one_mul,div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hA2 := chartA_norm (n:=n k) (M:=m (n k)) (hε k) (hs k) hsm
  set a := ‖chartA (n:=n k) (M:=m (n k)) (hε k) (hs k)‖ with ha
  have a0 : 0 ≤ a := norm_nonneg _
  have c1 : (1+a)^2 ≤ L := by simp only [L]; nlinarith [sq_nonneg (1-a)]
  have c2 : 1+a ≤ L := by simp only [L]; nlinarith [sq_nonneg (1-a)]
  have hC : hsN (toHartree (hε k) (hs k) (toMat (y k))) ≤ 1+2*stiffW 1 1 := by
    refine (hartree_coeff_norm (hε k) (hs k) (y k)).trans ?_
    rw [hy k,mul_one,← ha]; linarith
  have hTL : hsN (twoLeg (hartreeEnergyRoot (n k) (m (n k)) one_pos zero_le_one (hε k) (hs k))
      (toHartree (hε k) (hs k) (toMat (y k)))) ≤ τ := by
    refine (twoLeg_hartree (hε k) (hs k) hsm (y k)).trans ?_
    have f := faceMap_le (hys k).1
    rw [hy k,mul_one,← ha]
    refine le_trans ?_ h3.le
    have hd : 0 ≤ ε k*hexD := mul_nonneg (hε k) hexD_nonneg
    have k0 : 0 ≤ ‖kMap (energyRoot (n k) (m (n k)) (ε k)) (y k)‖ := norm_nonneg _
    have f0 : 0 ≤ ‖faceMap (y k)‖ := norm_nonneg _
    exact add_le_add (mul_le_mul c1 (by linarith) (by positivity) (by positivity))
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right c2 hd) zero_le_two)
  have r := h1 (hnM k) (hε k) (hs k) _ hεke hC hTL (hartree_coeff_symm (hε k) (hs k) (hys k))
    (hartree_coeff_shift (hε k) (hs k) (hys k))
  have q := hQ (n k) (m (n k)) (hnM k) (hε k) (hs k) hεk1 (y k) (hys k)
  rw [hy k] at q
  have q1 := (abs_le.mp q).1
  simp only [one_pow,mul_one] at q1
  linarith

end seqret

end
end SlabHeat3D.EulerSum
