import SlabHeat3D.StableModes
import SlabHeat3D.EffectiveMatrix
import SlabHeat3D.Bonded.ColumnLimit
import SlabHeat3D.TransverseInvariance
import Mathlib.Data.Matrix.PEquiv

/-! # M3, the proof of (stable): the sector in exact energy coordinates

Paper (technical.tex): "For the term of size `n` change to energy
coordinates of the exact stiffness `H_ex=(E_μ qq^T)^{-1}`. Let `K_0` be the
skew part in the Gaussian coefficient form, `B_0` the face momentum
derivative …"
Paper (stability.tex, before Lemma gap-face): "In the Gaussian inner
product the conservative part `K_0` is skew on it", on the symmetry sector.

The sector of `B` is invariant under transverse translations and
coordinate reflections and odd under the normal mirror. These site maps
preserve the potential, hence the Gibbs measure, hence `H_ex` and its root
`R=√H_ex`. In the exact energy coordinates `y=(Rq,p)` a centred quadratic
`y^TYy-μ[y^TYy]` with symmetric `Y` lies in the sector exactly when `Y` is
invariant under the translations and reflections and odd under the mirror
(`exQuad_inSector`). `K_0` and the symmetrized face momentum projection
preserve these coefficients (`sectorSym_liouv`, `sectorSym_face`).
-/

namespace SlabHeat3D.EulerSum
open MeasureTheory Matrix Finset
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder
noncomputable section
set_option backward.isDefEq.respectTransparency false

section perm
variable {n M : ℕ} [NeZero M]

/-- A site permutation preserving the potential preserves the Gibbs measure. -/
theorem gibbs_site_perm {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (σ : Site n M ≃ Site n M)
    (hp : ∀ q : Field n M,potential ν g ε (fun s => q (σ s))=potential ν g ε q) (f : Phase n M → ℝ) :
    ∫ x,f (phaseAct σ x) ∂gibbs n M ν g ε=∫ x,f x ∂gibbs n M ν g ε := by
  let F : Field n M ≃ᵐ Field n M := MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ.symm
  have hF (q : Field n M) (s : Site n M) : F q s=q (σ s) := by
    simp [F,MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply_eq_cast]
  let P : Phase n M ≃ᵐ Phase n M := MeasurableEquiv.prodCongr F F
  have hP : MeasurePreserving P volume volume :=
    (volume_measurePreserving_piCongrLeft (fun _ => ℝ) _).prod
      (volume_measurePreserving_piCongrLeft (fun _ => ℝ) _)
  have hPx (x : Phase n M) : P x=phaseAct σ x := Prod.ext (funext (hF x.1)) (funext (hF x.2))
  have hw (x : Phase n M) : weight ν g ε (phaseAct σ x).1 (phaseAct σ x).2=weight ν g ε x.1 x.2 := by
    have e := Equiv.sum_comp σ (fun s => x.2 s^2/2)
    simp only at e
    simp only [phaseAct,weight,hamiltonian,Function.comp_def,hp,e]
  rw [gibbs_integral_eq hν hg he,gibbs_integral_eq hν hg he]
  congr 1
  have key := hP.integral_comp' (fun x : Phase n M => weight ν g ε x.1 x.2*f x)
  rw [← key]
  congr 1; funext x
  rw [hPx,hw]

/-- The reflection of one transverse coordinate of the face. -/
def faceRefl (b : Bool) : Face M ≃ Face M :=
  if b then (Equiv.neg _).prodCongr (Equiv.refl _) else (Equiv.refl _).prodCongr (Equiv.neg _)

/-- The reflection of one transverse coordinate, as a permutation of sites. -/
def reflSite (b : Bool) : Site n M ≃ Site n M := (Equiv.refl _).prodCongr (faceRefl b)

theorem reflSite_apply (b : Bool) (s : Site n M) : reflSite b s=reflectSite b s := by
  cases b <;> rfl

theorem potential_reflSite (ν g ε : ℝ) (b : Bool) (q : Field n M) :
    potential ν g ε (fun s => q (reflSite b s))=potential ν g ε q := by
  unfold potential
  have e1 := Equiv.sum_comp (reflSite (n:=n) (M:=M) b) (fun s => ν^2*q s^2/2+ε*q s^4/4)
  have e3 (j : Fin n) := Equiv.sum_comp (faceRefl (M:=M) b)
    (fun a : Face M => (q (j.succ,a)-q (j.castSucc,a))^2)
  simp only at e1 e3
  have e2 : (∑ s : Site n M,((q (reflSite b (s.1,shiftY s.2))-q (reflSite b s))^2+
      (q (reflSite b (s.1,shiftZ s.2))-q (reflSite b s))^2))=
      ∑ s : Site n M,((q (s.1,shiftY s.2)-q s)^2+(q (s.1,shiftZ s.2)-q s)^2) := by
    rw [sum_add_distrib,sum_add_distrib]
    -- one direction is a relabelling by the reflection, the other by the reflected shift
    let eY : Site n M ≃ Site n M := (Equiv.refl _).prodCongr ((Equiv.addRight ((1,0) : Face M)).trans (faceRefl b))
    let eZ : Site n M ≃ Site n M := (Equiv.refl _).prodCongr ((Equiv.addRight ((0,1) : Face M)).trans (faceRefl b))
    cases b
    · congr 1
      · exact Fintype.sum_equiv (reflSite false) _ (fun s => (q (s.1,shiftY s.2)-q s)^2) fun s => by
          simp [reflSite,faceRefl,shiftY]
      · refine (Fintype.sum_equiv eZ _ (fun s => (q s-q (s.1,shiftZ s.2))^2) fun s => ?_).trans ?_
        · simp only [eZ,reflSite,faceRefl,shiftZ,Equiv.prodCongr_apply,Prod.map,Equiv.coe_refl,id,
            Equiv.trans_apply,Equiv.coe_addRight,Bool.false_eq_true,if_false,Equiv.neg_apply]
          simp only [add_zero,show ∀ x : ZMod M,-(x+1)+1=-x from fun x => by ring]
        · exact sum_congr rfl fun s _ => by ring
    · congr 1
      · refine (Fintype.sum_equiv eY _ (fun s => (q s-q (s.1,shiftY s.2))^2) fun s => ?_).trans ?_
        · simp only [eY,reflSite,faceRefl,shiftY,Equiv.prodCongr_apply,Prod.map,Equiv.coe_refl,id,
            Equiv.trans_apply,Equiv.coe_addRight,if_true,Equiv.neg_apply]
          simp only [add_zero,show ∀ x : ZMod M,-(x+1)+1=-x from fun x => by ring]
        · exact sum_congr rfl fun s _ => by ring
      · exact Fintype.sum_equiv (reflSite true) _ (fun s => (q (s.1,shiftZ s.2)-q s)^2) fun s => by
          simp [reflSite,faceRefl,shiftZ]
  have r (l : Fin (n+1)) (a : Face M) : reflSite b (l,a)=(l,faceRefl b a) := rfl
  simp only [r] at e1 e2 ⊢
  rw [e1,e2]; simp only [e3]

/-- The Gibbs measure is invariant under the transverse translations, the
coordinate reflections and the normal mirror. -/
theorem gibbs_transl_perm {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (c : Face M) (f : Phase n M → ℝ) :
    ∫ x,f (phaseAct (translSite c) x) ∂gibbs n M ν g ε=∫ x,f x ∂gibbs n M ν g ε :=
  gibbs_site_perm hν hg he _ (potential_transl ν g ε c) f

theorem gibbs_refl_perm {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (b : Bool) (f : Phase n M → ℝ) :
    ∫ x,f (phaseAct (reflSite b) x) ∂gibbs n M ν g ε=∫ x,f x ∂gibbs n M ν g ε :=
  gibbs_site_perm hν hg he _ (potential_reflSite ν g ε b) f

theorem gibbs_mirror_perm {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (f : Phase n M → ℝ) :
    ∫ x,f (phaseAct mirrorSite x) ∂gibbs n M ν g ε=∫ x,f x ∂gibbs n M ν g ε :=
  gibbs_site_perm hν hg he _ (Bonded.potential_mirror ν g ε) f

end perm

/-! ### `Σ`, `H_ex` and `R` under the site symmetries -/

section root
variable {n M : ℕ} [NeZero M]

theorem gibbsCov_site_perm {ν g ε : ℝ} (σ : Site n M ≃ Site n M)
    (hG : ∀ f : Phase n M → ℝ,∫ x,f (phaseAct σ x) ∂gibbs n M ν g ε=∫ x,f x ∂gibbs n M ν g ε) (i j : Site n M) :
    gibbsCov n M ν g ε (σ i) (σ j)=gibbsCov n M ν g ε i j :=
  hG fun x => x.1 i^1*x.1 j^1

theorem exactStiffness_site_perm {ν g ε : ℝ} (σ : Site n M ≃ Site n M)
    (hG : ∀ f : Phase n M → ℝ,∫ x,f (phaseAct σ x) ∂gibbs n M ν g ε=∫ x,f x ∂gibbs n M ν g ε) (i j : Site n M) :
    exactStiffness n M ν g ε (σ i) (σ j)=exactStiffness n M ν g ε i j := by
  have hs : (gibbsCov n M ν g ε).submatrix σ σ=gibbsCov n M ν g ε := by
    ext x y; exact gibbsCov_site_perm σ hG x y
  have := Matrix.inv_submatrix_equiv (gibbsCov n M ν g ε) σ σ
  rw [hs] at this
  have h2 := congrFun (congrFun this i) j
  rw [Matrix.submatrix_apply] at h2
  exact h2.symm

/-- **`R=√H_ex` is invariant under the site symmetries of the Gibbs measure.** -/
theorem energyRoot_site_perm {ε : ℝ} (σ : Site n M ≃ Site n M)
    (hG : ∀ f : Phase n M → ℝ,∫ x,f (phaseAct σ x) ∂gibbs n M 1 1 ε=∫ x,f x ∂gibbs n M 1 1 ε) (i j : Site n M) :
    energyRoot n M ε (σ i) (σ j)=energyRoot n M ε i j := by
  let P : Matrix (Site n M) (Site n M) ℝ := σ.toPEquiv.toMatrix
  have hc : Commute (exactStiffness n M 1 1 ε) P := by
    show _*P=P*_
    rw [PEquiv.mul_toMatrix_toPEquiv,PEquiv.toMatrix_toPEquiv_mul]
    ext a b
    simp only [submatrix_apply,id]
    have := exactStiffness_site_perm σ hG a (σ.symm b)
    rw [Equiv.apply_symm_apply] at this; exact this.symm
  have hr := (Commute.cfc_real hc Real.sqrt).eq
  rw [PEquiv.mul_toMatrix_toPEquiv,PEquiv.toMatrix_toPEquiv_mul] at hr
  have := congrFun (congrFun hr i) (σ j)
  simp only [submatrix_apply,id,Equiv.symm_apply_apply] at this
  exact this.symm

theorem gibbsCov_symm (ν g ε : ℝ) : (gibbsCov n M ν g ε)ᵀ=gibbsCov n M ν g ε := by
  ext i j; simp only [transpose_apply,gibbsCov,positionMoment,pow_one]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => mul_comm _ _)

theorem exact_posDef {ε : ℝ} (he : 0 ≤ ε) : (exactStiffness n M 1 1 ε).PosDef := by
  have hS : (gibbsCov n M 1 1 ε).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
    · rw [IsHermitian,conjTranspose_eq_transpose_of_trivial,gibbsCov_symm]
    · rw [star_trivial]; exact gibbs_cov_pos one_pos zero_le_one he x hx
  exact hS.inv

/-- `R·R=H_ex`. -/
theorem energyRoot_mul_self {ε : ℝ} (he : 0 ≤ ε) :
    energyRoot n M ε*energyRoot n M ε=exactStiffness n M 1 1 ε := by
  have h := exact_posDef (n:=n) (M:=M) he
  have e : energyRoot n M ε=CFC.sqrt (exactStiffness n M 1 1 ε) := by
    rw [CFC.sqrt_eq_real_sqrt _ h.posSemidef.nonneg,cfcₙ_eq_cfc]; rfl
  rw [e]; exact CFC.sqrt_mul_sqrt_self _ h.posSemidef.nonneg

/-- `RΣR=1`: the exact energy coordinates have unit position covariance. -/
theorem root_cov_root {ε : ℝ} (he : 0 ≤ ε) :
    energyRoot n M ε*gibbsCov n M 1 1 ε*energyRoot n M ε=1 := by
  have u := gibbs_cov_unit (n:=n) (M:=M) one_pos zero_le_one he
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp u
  have h1 : exactStiffness n M 1 1 ε*gibbsCov n M 1 1 ε=1 := Matrix.nonsing_inv_mul _ hd
  have h2 : gibbsCov n M 1 1 ε*exactStiffness n M 1 1 ε=1 := Matrix.mul_nonsing_inv _ hd
  have hc : Commute (exactStiffness n M 1 1 ε) (gibbsCov n M 1 1 ε) := by
    show _*_=_*_; rw [h1,h2]
  have hr : energyRoot n M ε*gibbsCov n M 1 1 ε=gibbsCov n M 1 1 ε*energyRoot n M ε :=
    (Commute.cfc_real hc Real.sqrt).eq
  rw [hr,Matrix.mul_assoc,energyRoot_mul_self he,h2]

end root

/-! ### The exact energy chart -/

section chart
variable {n M : ℕ} [NeZero M]

/-- A site permutation acting on both legs of the energy coordinates. -/
def coordPerm (σ : Site n M ≃ Site n M) : SlabCoord (Site n M) ≃ SlabCoord (Site n M) := Equiv.sumCongr σ σ

/-- The centred quadratic `y^TYy-μ[y^TYy]` in the exact energy coordinates `y=(Rq,p)`. -/
def exQuad (ε : ℝ) (Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) : Phase n M → ℝ :=
  centeredEnergyQuadratic 1 1 ε (energyRoot n M ε) Y

theorem chart_site_perm {R : Matrix (Site n M) (Site n M) ℝ} (σ : Site n M ≃ Site n M)
    (hR : ∀ i j,R (σ i) (σ j)=R i j) (x : Phase n M) :
    energyChart R (phaseAct σ x)=energyChart R x ∘ coordPerm σ := by
  funext a
  rcases a with i|i
  · simp only [energyChart,phaseAct,Function.comp_apply,coordPerm,Equiv.sumCongr_apply,Sum.map_inl,
      Sum.elim_inl,mulVec,dotProduct]
    rw [← Equiv.sum_comp σ (fun t => R (σ i) t*x.1 t)]
    exact sum_congr rfl fun t _ => by rw [hR]
  · rfl

theorem quad_site_perm {R : Matrix (Site n M) (Site n M) ℝ} (σ : Site n M ≃ Site n M)
    (hR : ∀ i j,R (σ i) (σ j)=R i j) (Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ)
    (x : Phase n M) :
    energyQuadratic R Y (phaseAct σ x)=
      energyQuadratic R (Y.submatrix (coordPerm σ).symm (coordPerm σ).symm) x := by
  simp only [energyQuadratic,chart_site_perm σ hR,Function.comp_apply,submatrix_apply]
  symm
  rw [← Equiv.sum_comp (coordPerm σ)]
  refine sum_congr rfl fun a _ => ?_
  rw [← Equiv.sum_comp (coordPerm σ)]
  simp only [Equiv.symm_apply_apply]

theorem exQuad_site_perm {ε : ℝ} (σ : Site n M ≃ Site n M)
    (hG : ∀ f : Phase n M → ℝ,∫ x,f (phaseAct σ x) ∂gibbs n M 1 1 ε=∫ x,f x ∂gibbs n M 1 1 ε)
    (Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) :
    exQuad ε Y ∘ phaseAct σ=exQuad ε (Y.submatrix (coordPerm σ).symm (coordPerm σ).symm) := by
  have hR := energyRoot_site_perm σ hG
  funext x
  simp only [Function.comp_apply,exQuad,centeredEnergyQuadratic,quad_site_perm σ hR]
  congr 1
  rw [← hG]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z => quad_site_perm σ hR Y z)

theorem exQuad_neg (ε : ℝ) (Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) :
    exQuad ε (-Y)=-exQuad ε Y := by
  have e (x : Phase n M) : energyQuadratic (energyRoot n M ε) (-Y) x=-energyQuadratic (energyRoot n M ε) Y x := by
    rw [show -Y=(-1:ℝ) • Y by simp,energyQuadratic_smul]; ring
  funext x
  simp only [exQuad,centeredEnergyQuadratic,e,integral_neg,Pi.neg_apply]; ring

/-- The exact energy chart is onto. -/
theorem exact_chart_surjective {ε : ℝ} (he : 0 ≤ ε) (y : SlabCoord (Site n M) → ℝ) :
    ∃ x : Phase n M,energyChart (energyRoot n M ε) x=y := by
  refine ⟨((gibbsCov n M 1 1 ε*energyRoot n M ε) *ᵥ (y ∘ Sum.inl),y ∘ Sum.inr),?_⟩
  funext a
  rcases a with i|i
  · simp [energyChart,mulVec_mulVec,← Matrix.mul_assoc,root_cov_root he]
  · simp [energyChart]

/-- Two symmetric exact coefficients with the same centred quadratic are equal. -/
theorem exQuad_inj {ε : ℝ} (he : 0 ≤ ε) {Y Y' : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ}
    (hY : Yᵀ=Y) (hY' : Y'ᵀ=Y') (h : exQuad ε Y=exQuad ε Y') : Y=Y' := by
  have e0 (Z : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) :
      energyQuadratic (energyRoot n M ε) Z 0=0 := by
    simp [energyQuadratic,energyChart]
  have h0 := congrFun h 0
  simp only [exQuad,centeredEnergyQuadratic,e0] at h0
  have q (x : Phase n M) : energyQuadratic (energyRoot n M ε) (Y-Y') x=0 := by
    have hx := congrFun h x
    simp only [exQuad,centeredEnergyQuadratic] at hx
    rw [sub_eq_add_neg,energyQuadratic_add,show -Y'=(-1:ℝ) • Y' by simp,energyQuadratic_smul]
    linarith
  have z : Y-Y'=0 := by
    apply symmetric_quadratic_zero (by rw [transpose_sub,hY,hY'])
    intro y
    obtain ⟨x,hx⟩ := exact_chart_surjective he y
    simpa only [energyQuadratic,hx] using q x
  exact sub_eq_zero.mp z

/-- **The sector on exact coefficients**: symmetric, invariant under the
transverse translations and the coordinate reflections, odd under the
normal mirror. -/
def SectorSym (Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) : Prop :=
  Yᵀ=Y ∧ (∀ c : Face M,Y.submatrix (coordPerm (translSite c)).symm (coordPerm (translSite c)).symm=Y) ∧
    (∀ b : Bool,Y.submatrix (coordPerm (reflSite b)).symm (coordPerm (reflSite b)).symm=Y) ∧
    Y.submatrix (coordPerm mirrorSite).symm (coordPerm mirrorSite).symm=-Y

theorem shiftSite_eq (c : Face M) : (shiftSite c : Site n M → Site n M)=translSite c := rfl

theorem reflectSite_eq (b : Bool) : (reflectSite b : Site n M → Site n M)=reflSite b :=
  funext fun s => (reflSite_apply b s).symm

/-- **A centred exact quadratic lies in the sector exactly when its symmetric
coefficient satisfies the sector conditions.** -/
theorem exQuad_inSector {ε : ℝ} (he : 0 ≤ ε) {Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ}
    (hY : Yᵀ=Y) : InSector (exQuad ε Y) ↔ SectorSym Y := by
  have st (σ : Site n M ≃ Site n M) : (Y.submatrix (coordPerm σ).symm (coordPerm σ).symm)ᵀ=
      Y.submatrix (coordPerm σ).symm (coordPerm σ).symm := by
    rw [transpose_submatrix,hY]
  have hn : (-Y)ᵀ=-Y := by rw [transpose_neg,hY]
  unfold InSector SectorSym
  simp only [shiftSite_eq,reflectSite_eq,
    exQuad_site_perm _ (gibbs_transl_perm one_pos zero_le_one he _),
    exQuad_site_perm _ (gibbs_refl_perm one_pos zero_le_one he _),
    exQuad_site_perm _ (gibbs_mirror_perm one_pos zero_le_one he),← exQuad_neg]
  constructor
  · rintro ⟨h1,h2,h3⟩
    exact ⟨hY,fun c => exQuad_inj he (st _) hY (h1 c),fun b => exQuad_inj he (st _) hY (h2 b),
      exQuad_inj he (st _) hn h3⟩
  · rintro ⟨-,h1,h2,h3⟩
    exact ⟨fun c => by rw [h1 c],fun b => by rw [h2 b],by rw [h3]⟩

end chart

/-! ### `K_0` and the face projection preserve the sector -/

section preserve
variable {n M : ℕ} [NeZero M]

theorem flowGen_site_perm {R : Matrix (Site n M) (Site n M) ℝ} (σ : Site n M ≃ Site n M)
    (hR : ∀ i j,R (σ i) (σ j)=R i j) :
    (flowGen R).submatrix (coordPerm σ).symm (coordPerm σ).symm=flowGen R := by
  have hR' (i j : Site n M) : R (σ.symm i) (σ.symm j)=R i j := by
    rw [← hR,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  ext (i|i) (j|j) <;> simp [flowGen,coordPerm,hR']

theorem liouv_site_perm {R : Matrix (Site n M) (Site n M) ℝ} (σ : Site n M ≃ Site n M)
    (hR : ∀ i j,R (σ i) (σ j)=R i j) (Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) :
    (liouv R Y).submatrix (coordPerm σ).symm (coordPerm σ).symm=
      liouv R (Y.submatrix (coordPerm σ).symm (coordPerm σ).symm) := by
  have hA := flowGen_site_perm σ hR
  simp only [liouv]
  conv_rhs => rw [← hA]
  rw [transpose_submatrix,submatrix_mul_equiv,submatrix_mul_equiv]
  rfl

theorem liouv_symm {R : Matrix (Site n M) (Site n M) ℝ} {Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ}
    (hY : Yᵀ=Y) : (liouv R Y)ᵀ=liouv R Y := by
  simp only [liouv,transpose_add,transpose_mul,transpose_transpose,hY]; abel

theorem liouv_neg (R : Matrix (Site n M) (Site n M) ℝ) (Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) :
    liouv R (-Y)=-liouv R Y := by
  simp only [liouv,Matrix.mul_neg,Matrix.neg_mul]; abel

/-- **`K_0` preserves the sector coefficients.** -/
theorem sectorSym_liouv {ε : ℝ} (he : 0 ≤ ε) {Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ}
    (hY : SectorSym Y) : SectorSym (liouv (energyRoot n M ε) Y) := by
  obtain ⟨h0,h1,h2,h3⟩ := hY
  refine ⟨liouv_symm h0,fun c => ?_,fun b => ?_,?_⟩
  · rw [liouv_site_perm _ (energyRoot_site_perm _ (gibbs_transl_perm one_pos zero_le_one he c)),h1]
  · rw [liouv_site_perm _ (energyRoot_site_perm _ (gibbs_refl_perm one_pos zero_le_one he b)),h2]
  · rw [liouv_site_perm _ (energyRoot_site_perm _ (gibbs_mirror_perm one_pos zero_le_one he)),h3,liouv_neg]

/-- The face multiplicity of an energy coordinate: the number of baths acting
on a momentum (both baths act on the single layer of a one-layer slab). -/
def faceW : SlabCoord (Site n M) → ℝ
  | Sum.inl _ => 0
  | Sum.inr s => (if s.1=0 then 1 else 0)+(if s.1=Fin.last n then 1 else 0)

/-- The symmetrized face momentum projection on coefficients,
`Y ↦ (WY+YW)/2` with `W` the face multiplicity. -/
def faceProj (Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) :
    Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ :=
  Matrix.of fun a b => (faceW a+faceW b)/2*Y a b

theorem faceW_site_perm (σ : Site n M ≃ Site n M) (hσ : ∀ s,faceW (Sum.inr (σ s))=faceW (Sum.inr s))
    (a : SlabCoord (Site n M)) : faceW ((coordPerm σ).symm a)=faceW a := by
  rcases a with i|i
  · rfl
  · have := hσ (σ.symm i)
    rw [Equiv.apply_symm_apply] at this
    exact this.symm

theorem faceProj_site_perm (σ : Site n M ≃ Site n M) (hσ : ∀ s,faceW (Sum.inr (σ s))=faceW (Sum.inr s))
    (Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) :
    (faceProj Y).submatrix (coordPerm σ).symm (coordPerm σ).symm=
      faceProj (Y.submatrix (coordPerm σ).symm (coordPerm σ).symm) := by
  ext a b
  simp only [faceProj,submatrix_apply,of_apply,faceW_site_perm σ hσ]

theorem faceW_mirror (s : Site n M) : faceW (Sum.inr (mirrorSite s))=faceW (Sum.inr s) := by
  simp only [faceW,mirrorSite,Equiv.prodCongr_apply,Prod.map,Fin.revPerm_apply,Equiv.coe_refl,id]
  have e1 : s.1.rev=0 ↔ s.1=Fin.last n := by
    rw [Fin.rev_eq_iff,Fin.rev_zero]
  have e2 : s.1.rev=Fin.last n ↔ s.1=0 := by
    rw [Fin.rev_eq_iff,Fin.rev_last]
  simp only [e1,e2]; ring

/-- **The symmetrized face projection preserves the sector coefficients.** -/
theorem sectorSym_faceProj {Y : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ}
    (hY : SectorSym Y) : SectorSym (faceProj Y) := by
  obtain ⟨h0,h1,h2,h3⟩ := hY
  refine ⟨?_,fun c => ?_,fun b => ?_,?_⟩
  · ext a b
    have := congrFun (congrFun h0 a) b
    simp only [transpose_apply] at this
    simp only [transpose_apply,faceProj,of_apply,this]; ring
  · rw [faceProj_site_perm _ (fun s => rfl),h1]
  · rw [faceProj_site_perm _ (fun s => by cases b <;> rfl),h2]
  · rw [faceProj_site_perm _ faceW_mirror,h3]
    ext a b; simp only [faceProj,of_apply,neg_apply]; ring

end preserve

end
end SlabHeat3D.EulerSum
