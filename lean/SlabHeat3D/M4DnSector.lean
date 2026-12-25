import SlabHeat3D.M4HartreeSym
import SlabHeat3D.FiniteFourthReturn
import SlabHeat3D.M4DFDecomp

/-!
# M4: `D_n` preserves the symmetry sector

The paper reads `D_F=-nεO_4𝖱_2O_2^{-1}F-b_0O_2D_nO_2^{-1}F` in the symmetry sector; the Lean `K_e`
projects onto the sector space, so `Π_{Q_2}O_2D_nC=O_2D_nC` is needed. A site permutation `σ` that
fixes the Hartree root and the frictions commutes with every piece of
`D_nC=∫_0^n𝖱_2^*e^{tL^{(4)}}𝖱_2C\,dt`: the rise `𝖱_2` (`energyR2_perm`), the four-leg harmonic
generator and its flow (`flow_perm`), the adjoint `𝖱_2^*` (`r2adj_perm`), hence `D_n` (`dn_perm`).
The translations, reflections and the mirror are such permutations, and the sector condition on
`C` is `π_σC=χ_σC` (`o2_perm`), so `D_n` maps sector coefficients to sector coefficients
(`dn_sector`), and `D_F` takes the paper's form exactly (`dF_paper`).
-/

namespace SlabHeat3D.EulerSum
open Matrix Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "T₄" => FourSlots J → ℝ

/-- The site permutation on the four slots. -/
def e4 (σ : I ≃ I) (t : FourSlots J) : FourSlots J :=
  ((coordPerm σ t.1.1,coordPerm σ t.1.2),(coordPerm σ t.2.1,coordPerm σ t.2.2))

omit [NeZero M] in
theorem row_perm {A : Matrix I I ℝ} (σ : I ≃ I) (hA : ∀ i j,A (σ i) (σ j)=A i j) (i : I) (x : J) :
    energyPositionRow A (σ i) (coordPerm σ x)=energyPositionRow A i x := by
  cases x <;> simp [energyPositionRow,coordPerm,hA]

omit [NeZero M] in
theorem drift_perm {U : Matrix I I ℝ} (σ : I ≃ I) (hU : ∀ i j,U (σ i) (σ j)=U i j)
    (hf : ∀ s,friction (σ s)=friction s) (a b : J) :
    energyDriftMatrix U (coordPerm σ a) (coordPerm σ b)=energyDriftMatrix U a b := by
  cases a <;> cases b <;> simp [energyDriftMatrix,coordPerm,hU,diagonal,hf,σ.injective.eq_iff]

theorem first_perm {B : Matrix J J ℝ} (σ : I ≃ I) (hB : ∀ a b,B (coordPerm σ a) (coordPerm σ b)=B a b)
    (G : T₄) (t : FourSlots J) : firstCoefficientLeg B (G ∘ e4 σ) t=firstCoefficientLeg B G (e4 σ t) := by
  simp only [firstCoefficientLeg,mulVec,dotProduct,transpose_apply,Function.comp_apply,e4]
  symm
  rw [← Equiv.sum_comp (coordPerm σ)]
  exact Finset.sum_congr rfl fun a _ => by rw [hB]

theorem rot_perm (σ : I ≃ I) (r : FourSlots J ≃ FourSlots J) (hr : ∀ t,e4 σ (r t)=r (e4 σ t))
    {B : Matrix J J ℝ} (hB : ∀ a b,B (coordPerm σ a) (coordPerm σ b)=B a b) (G : T₄) (t : FourSlots J) :
    rotatedCoefficientLeg B r (G ∘ e4 σ) t=rotatedCoefficientLeg B r G (e4 σ t) := by
  have hr' : ∀ t,e4 σ (r.symm t)=r.symm (e4 σ t) := fun t => by
    have := hr (r.symm t); rw [Equiv.apply_symm_apply] at this
    rw [this,Equiv.symm_apply_apply]
  unfold rotatedCoefficientLeg
  have e : (G ∘ e4 σ) ∘ r.symm=(G ∘ r.symm) ∘ e4 σ := funext fun t => by simp [hr']
  rw [e,first_perm σ hB,hr]

theorem gen_perm {U : Matrix I I ℝ} (σ : I ≃ I) (hU : ∀ i j,U (σ i) (σ j)=U i j)
    (hf : ∀ s,friction (σ s)=friction s) (G : T₄) (t : FourSlots J) :
    fourthHarmonicGenerator U (G ∘ e4 σ) t=fourthHarmonicGenerator U G (e4 σ t) := by
  have hB := drift_perm σ hU hf
  have c1 : ∀ t,e4 σ (rotateFour t)=rotateFour (e4 σ t) := fun t => rfl
  have c2 : ∀ t,e4 σ (fourRot2 t)=fourRot2 (e4 σ t) := fun t => rfl
  have c3 : ∀ t,e4 σ (fourRot3 t)=fourRot3 (e4 σ t) := fun t => rfl
  simp only [fourthHarmonicGenerator]
  rw [first_perm σ hB,rot_perm σ _ c1 hB,rot_perm σ _ c2 hB,rot_perm σ _ c3 hB]

/-- The pullback by `σ` on four-slot tensors. -/
def pullOp (σ : I ≃ I) : (T₄) →L[ℝ] (T₄) :=
  LinearMap.toContinuousLinearMap { toFun := fun F => F ∘ e4 σ, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

theorem flow_perm {U : Matrix I I ℝ} (σ : I ≃ I) (hU : ∀ i j,U (σ i) (σ j)=U i j)
    (hf : ∀ s,friction (σ s)=friction s) (s : ℝ) (F : T₄) :
    fourthHarmonicFlow U s (F ∘ e4 σ)=fourthHarmonicFlow U s F ∘ e4 σ := by
  have hc : Commute (pullOp σ) (fourthHarmonicOperator U) := by
    apply ContinuousLinearMap.ext; intro G; funext t
    change fourthHarmonicGenerator U G (e4 σ t)=fourthHarmonicGenerator U (G ∘ e4 σ) t
    exact (gen_perm σ hU hf G t).symm
  have h := (hc.smul_right s).exp_right.eq
  have a := congrArg (fun L : (T₄) →L[ℝ] (T₄) => L F) h
  exact a.symm

theorem cubic_perm {A : Matrix I I ℝ} (σ : I ≃ I) (hA : ∀ i j,A (σ i) (σ j)=A i j) (C : Matrix J J ℝ)
    (t : FourSlots J) :
    cubicTensorSlot A (C.submatrix (coordPerm σ) (coordPerm σ)) t=cubicTensorSlot A C (e4 σ t) := by
  unfold cubicTensorSlot e4
  symm
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [row_perm σ hA,submatrix_apply]
  rfl

theorem energyR2_perm {A : Matrix I I ℝ} (σ : I ≃ I) (hA : ∀ i j,A (σ i) (σ j)=A i j) (C : Matrix J J ℝ) :
    energyR2 A (C.submatrix (coordPerm σ) (coordPerm σ))=energyR2 A C ∘ e4 σ := by
  funext t
  simp only [energyR2,Function.comp_apply,cubic_perm σ hA]
  rfl

theorem r2adj_perm {A : Matrix I I ℝ} (σ : I ≃ I) (hA : ∀ i j,A (σ i) (σ j)=A i j) (F : T₄) :
    energyR2Adjoint A (F ∘ e4 σ)=(energyR2Adjoint A F).submatrix (coordPerm σ) (coordPerm σ) := by
  have h3 (d : J) (i : I) : threePositionContraction A (F ∘ e4 σ) d i=
      threePositionContraction A F (coordPerm σ d) (σ i) := by
    unfold threePositionContraction
    symm
    rw [← Equiv.sum_comp (coordPerm σ)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Equiv.sum_comp (coordPerm σ)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Equiv.sum_comp (coordPerm σ)]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [row_perm σ hA,Function.comp_apply,e4]
  have hm (d j : J) : momentumColumnReturn A (F ∘ e4 σ) d j=
      momentumColumnReturn A F (coordPerm σ d) (coordPerm σ j) := by
    cases j with
    | inl k => rfl
    | inr k => exact h3 d k
  ext a b
  simp only [energyR2Adjoint,submatrix_apply,hm]

variable {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<(1:ℝ)^4)
local notation "U" => hartreeEnergyRoot n M one_pos zero_le_one hε hs

/-- **`D_n` commutes with a symmetry.** -/
theorem dn_perm (σ : I ≃ I) (hU : ∀ i j,U (σ i) (σ j)=U i j) (hf : ∀ s,friction (σ s)=friction s)
    (C : Matrix J J ℝ) :
    physicalFourthReturn one_pos zero_le_one hε hs (C.submatrix (coordPerm σ) (coordPerm σ))=
      (physicalFourthReturn one_pos zero_le_one hε hs C).submatrix (coordPerm σ) (coordPerm σ) := by
  have hA := inv_perm _ σ hU
  ext a b
  simp only [physicalFourthReturn,submatrix_apply]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [energyR2_perm σ hA,flow_perm σ hU hf,r2adj_perm σ hA,submatrix_apply]

/-! ### The sector in Hartree coordinates -/

omit [NeZero M] in
theorem fric_transl (c : Face M) (s : I) : friction (translSite c s)=friction s := rfl

omit [NeZero M] in
theorem fric_refl (b : Bool) (s : I) : friction (reflSite b s)=friction s := rfl

omit [NeZero M] in
theorem fric_mirror (r : I) : friction (mirrorSite r)=friction r := by
  have e : r.1.rev=0 ↔ r.1=Fin.last n := by rw [←Fin.rev_last n,Fin.rev_inj]
  have k : r.1.rev=Fin.last n ↔ r.1=0 := by rw [←Fin.rev_zero n,Fin.rev_inj]
  unfold friction
  change (if r.1.rev=0 then (1:ℝ) else 0)+(if r.1.rev=Fin.last n then 1 else 0)=_
  simp only [e,k,add_comm]

/-- `O_2` commutes with a symmetry of the Hartree root and of the Gibbs state. -/
theorem physO2_site_perm (σ : I ≃ I) (hU : ∀ i j,U (σ i) (σ j)=U i j)
    (hG : ∀ f : Phase n M → ℝ,∫ x,f (phaseAct σ x) ∂gibbs n M 1 1 ε=∫ x,f x ∂gibbs n M 1 1 ε)
    (Y : Matrix J J ℝ) :
    physicalO2 one_pos zero_le_one hε hs Y ∘ phaseAct σ=
      physicalO2 one_pos zero_le_one hε hs (Y.submatrix (coordPerm σ).symm (coordPerm σ).symm) := by
  funext x
  simp only [Function.comp_apply,physicalO2,centeredEnergyQuadratic,quad_site_perm σ hU]
  congr 1
  rw [← hG]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z => quad_site_perm σ hU Y z)

include hε in
theorem physO2_neg (Y : Matrix J J ℝ) :
    physicalO2 one_pos zero_le_one hε hs (-Y)=-physicalO2 one_pos zero_le_one hε hs Y := by
  have h := physicalO2_smul (n:=n) (M:=M) one_pos zero_le_one hε hs (-1) Y
  rw [show (-1:ℝ) • Y=-Y by simp] at h
  rw [h]; funext x; simp

theorem hchart_surj (y : J → ℝ) : ∃ x : Phase n M,energyChart U x=y := by
  refine ⟨(U⁻¹ *ᵥ (y ∘ Sum.inl),y ∘ Sum.inr),?_⟩
  have hu := (physical_energy_root_inverse (n:=n) (M:=M) one_pos zero_le_one hε hs).2.1
  funext a
  rcases a with i|i
  · simp [energyChart,mulVec_mulVec,hu]
  · simp [energyChart]

/-- Two symmetric Hartree coefficients with the same `O_2` are equal. -/
theorem physO2_inj {Y Y' : Matrix J J ℝ} (hY : Yᵀ=Y) (hY' : Y'ᵀ=Y')
    (h : physicalO2 one_pos zero_le_one hε hs Y=physicalO2 one_pos zero_le_one hε hs Y') : Y=Y' := by
  have e0 (Z : Matrix J J ℝ) : energyQuadratic U Z 0=0 := by simp [energyQuadratic,energyChart]
  have h0 := congrFun h 0
  simp only [physicalO2,centeredEnergyQuadratic,e0] at h0
  have q (x : Phase n M) : energyQuadratic U (Y-Y') x=0 := by
    have hx := congrFun h x
    simp only [physicalO2,centeredEnergyQuadratic] at hx
    rw [sub_eq_add_neg,energyQuadratic_add,show -Y'=(-1:ℝ) • Y' by simp,energyQuadratic_smul]
    linarith
  have z : Y-Y'=0 := by
    apply symmetric_quadratic_zero (by rw [transpose_sub,hY,hY'])
    intro y
    obtain ⟨x,hx⟩ := hchart_surj hε hs y
    simpa only [energyQuadratic,hx] using q x
  exact sub_eq_zero.mp z

/-- **A sector coefficient in Hartree coordinates satisfies the matrix sector conditions.** -/
theorem physO2_inSector {C : Matrix J J ℝ} (hC : Cᵀ=C) :
    InSector (physicalO2 one_pos zero_le_one hε hs C) ↔ SectorSym C := by
  have st (σ : I ≃ I) : (C.submatrix (coordPerm σ).symm (coordPerm σ).symm)ᵀ=
      C.submatrix (coordPerm σ).symm (coordPerm σ).symm := by rw [transpose_submatrix,hC]
  have hn : (-C)ᵀ=-C := by rw [transpose_neg,hC]
  unfold InSector SectorSym
  simp only [shiftSite_eq,reflectSite_eq,
    physO2_site_perm hε hs _ (hroot_transl hε hs _) (gibbs_transl_perm one_pos zero_le_one hε _),
    physO2_site_perm hε hs _ (hroot_refl hε hs _) (gibbs_refl_perm one_pos zero_le_one hε _),
    physO2_site_perm hε hs _ (hroot_mirror hε hs) (gibbs_mirror_perm one_pos zero_le_one hε),
    ← physO2_neg hε hs]
  constructor
  · rintro ⟨h1,h2,h3⟩
    exact ⟨hC,fun c => physO2_inj hε hs (st _) hC (h1 c),fun b => physO2_inj hε hs (st _) hC (h2 b),
      physO2_inj hε hs (st _) hn h3⟩
  · rintro ⟨-,h1,h2,h3⟩
    exact ⟨fun c => by rw [h1 c],fun b => by rw [h2 b],by rw [h3]⟩

omit [NeZero M] in
theorem coordPerm_symm (σ : I ≃ I) : (coordPerm σ).symm=coordPerm (n:=n) (M:=M) σ.symm := by
  ext x; cases x <;> rfl

/-- One sector condition passes from `C` to `D_nC`. -/
theorem dn_one (σ : I ≃ I) (hU : ∀ i j,U (σ i) (σ j)=U i j) (hf : ∀ s,friction (σ s)=friction s)
    {C : Matrix J J ℝ} (c : ℝ) (h : C.submatrix (coordPerm σ).symm (coordPerm σ).symm=c • C) :
    (physicalFourthReturn one_pos zero_le_one hε hs C).submatrix (coordPerm σ).symm (coordPerm σ).symm=
      c • physicalFourthReturn one_pos zero_le_one hε hs C := by
  have hU' : ∀ i j,U (σ.symm i) (σ.symm j)=U i j := fun i j => by
    rw [← hU,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  have hf' : ∀ s,friction (σ.symm s)=friction s := fun s => by
    rw [← hf,Equiv.apply_symm_apply]
  rw [coordPerm_symm] at h ⊢
  rw [← dn_perm hε hs σ.symm hU' hf',h,physicalFourthReturn_smul]

/-- **`D_n` preserves the symmetry sector.** -/
theorem dn_sector (C : sectorCoeff (n:=n) (M:=M) one_pos zero_le_one hε hs) :
    physicalFourthReturn one_pos zero_le_one hε hs C.1 ∈ sectorCoeff (n:=n) (M:=M) one_pos zero_le_one hε hs := by
  have hS := (physO2_inSector hε hs C.2.1).mp C.2.2
  set D := physicalFourthReturn one_pos zero_le_one hε hs C.1
  have hD : Dᵀ=D := by
    ext a b; exact (physical_fourth_return_symmetric one_pos zero_le_one hε hs C.1 a b).symm
  refine ⟨hD,(physO2_inSector hε hs hD).mpr ⟨hD,fun c => ?_,fun b => ?_,?_⟩⟩
  · have := dn_one hε hs _ (hroot_transl hε hs c) (fric_transl c) 1 (by rw [one_smul]; exact hS.2.1 c)
    rwa [one_smul] at this
  · have := dn_one hε hs _ (hroot_refl hε hs b) (fric_refl b) 1 (by rw [one_smul]; exact hS.2.2.1 b)
    rwa [one_smul] at this
  · have := dn_one hε hs _ (hroot_mirror hε hs) fric_mirror (-1) (by rw [neg_one_smul]; exact hS.2.2.2)
    rwa [neg_one_smul] at this

/-- The `O_2` of a sector coefficient lies in the sector space. -/
theorem o2_mem_Q2 {C : Matrix J J ℝ} (hC : C ∈ sectorCoeff (n:=n) (M:=M) one_pos zero_le_one hε hs) :
    o2Lin one_pos zero_le_one hε hs C ∈ quadSpace (n:=n) (M:=M) one_pos zero_le_one hε hs :=
  ⟨⟨C,hC⟩,rfl⟩

/-- **`D_F` in the paper's form**: `D_F=-nεO_4𝖱_2C-b_0O_2D_nC` with `F=O_2C`, `b_0=nε^2`. -/
theorem dF_paper (m : ℕ) (hm : 1 ≤ m) (F : gibbsPolynomialSpace (n:=n) (M:=M) one_pos zero_le_one hε (2*(m+1)))
    (hF : pi2V one_pos zero_le_one hε hs (m+1) (Nat.le_add_left 1 m) F=F) :
    ∃ C : sectorCoeff (n:=n) (M:=M) one_pos zero_le_one hε hs,
      (F : Lp ℝ 2 (gibbs n M 1 1 ε))=o2Lin one_pos zero_le_one hε hs C.1 ∧
      ((kgV one_pos zero_le_one hε (m+1) F-keV one_pos zero_le_one hε hs (m+1) (Nat.le_add_left 1 m)
        (effectiveMatrix one_pos zero_le_one hε hs) F : gibbsPolynomialSpace (n:=n) (M:=M) one_pos zero_le_one hε (2*(m+1))) :
          Lp ℝ 2 (gibbs n M 1 1 ε))=
        (-(n:ℝ)*ε) • physicalO4 one_pos zero_le_one hε hs (energyR2 (hartreeEnergyRoot n M one_pos zero_le_one hε hs)⁻¹ C.1)-
          ((n:ℝ)*ε^2) • o2Lin one_pos zero_le_one hε hs (dnLin one_pos zero_le_one hε hs C.1) := by
  obtain ⟨C,h1,h2⟩ := dF_eq hε hs m hm F hF
  refine ⟨C,h1,?_⟩
  have e : (quadSpace (n:=n) (M:=M) one_pos zero_le_one hε hs).starProjection
      (o2Lin one_pos zero_le_one hε hs (dnLin one_pos zero_le_one hε hs C.1))=
        o2Lin one_pos zero_le_one hε hs (dnLin one_pos zero_le_one hε hs C.1) :=
    Submodule.starProjection_eq_self_iff.mpr (o2_mem_Q2 hε hs (dn_sector hε hs C))
  rw [h2,e]

end
end SlabHeat3D.EulerSum
