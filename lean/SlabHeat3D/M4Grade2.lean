import SlabHeat3D.StableEquation
import SlabHeat3D.EnergyTopExpansion
import SlabHeat3D.QuarticGradeAscent

/-!
# M4: the degree-two Gibbs grade consists of centred exact quadratics

technical.tex, the identity `D_F=-nεO_4𝖱_2O_2^{-1}F-b_0O_2D_nO_2^{-1}F` is read against an arbitrary
test `x` of degree `≤d_*`. Its degree-two part needs the whole degree-two grade, not only the sector
`quadSpace`. Here (`ν=g=1`): every vector of `gibbsNextGrade 0` (degree `≤2`, orthogonal to the
constants) is `exTrial Y=v(y^TYy-μ[y^TYy])` for a symmetric exact coefficient `Y` (`grade2_exTrial`),
and conversely (`exTrial_grade2`).
-/

namespace SlabHeat3D
open MeasureTheory Matrix Finset EulerSum
open scoped InnerProductSpace
noncomputable section

variable {n M : ℕ} [NeZero M]
local notation "Ph" => Phase n M
local notation "Pol" => ParityPolynomial (Phase n M)
local notation "J" => SlabCoord (Site n M)

/-- A degree-zero parity polynomial is constant. -/
theorem pol0_const {d : ℕ} {f : Ph → ℝ} (hf : Pol d f) (hd : d=0) : ∃ c : ℝ,∀ x,f x=c := by
  induction hf with
  | const c => exact ⟨c,fun _ => rfl⟩
  | zero d => exact ⟨0,fun _ => rfl⟩
  | add _ _ ih1 ih2 =>
    obtain ⟨a,ha⟩ := ih1 hd; obtain ⟨b,hb⟩ := ih2 hd
    exact ⟨a+b,fun x => by simp only [ha,hb]⟩
  | scale c _ ih => obtain ⟨a,ha⟩ := ih hd; exact ⟨c*a,fun x => by simp only [ha]⟩
  | pad _ _ => omega
  | factor _ _ _ => omega

/-- Two slots: the energy slots are the energy quadratic of the coefficient `a ![i,j]`. -/
theorem energySlots_two (U : Matrix (Site n M) (Site n M) ℝ) (a : SlotArray J 2) (x : Ph) :
    energySlots U a x=energyQuadratic U (Matrix.of fun i j => a ![i,j]) x := by
  unfold energySlots slotEval slotPair slotWeight energyQuadratic
  rw [← (piFinTwoEquiv (fun _ => J)).symm.sum_comp,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [Fin.prod_univ_two]
  left; rfl

theorem energyQuadratic_symmPart (U : Matrix (Site n M) (Site n M) ℝ) (C : Matrix J J ℝ) (x : Ph) :
    energyQuadratic U C x=energyQuadratic U ((1/2:ℝ) • (C+Cᵀ)) x := by
  rw [energyQuadratic_smul,energyQuadratic_add]
  have : energyQuadratic U Cᵀ x=energyQuadratic U C x := by
    unfold energyQuadratic; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp only [transpose_apply]; ring
  rw [this]; ring

variable {ε : ℝ} (hε : 0≤ε)
local notation "G" => gibbs n M 1 1 ε
local notation "H" => Lp ℝ 2 (gibbs n M 1 1 ε)

include hε in
theorem exQuad_mean (Y : Matrix J J ℝ) : ∫ x,exQuad ε Y x ∂G=0 := by
  haveI := gibbs_probability (n:=n) (M:=M) one_pos zero_le_one hε
  have hi := (physical_temperate_integrable (ν:=1) (g:=1) (ε:=ε) one_pos zero_le_one hε
    (energy_quadratic_poly (energyRoot n M ε) Y).temperate).1
  simp only [exQuad,centeredEnergyQuadratic]
  rw [integral_sub hi (integrable_const _),integral_const]; simp

include hε in
/-- **The centred exact quadratics lie in the degree-two grade.** -/
theorem exTrial_grade2 (Y : Matrix J J ℝ) :
    exTrial hε Y ∈ gibbsNextGrade (n:=n) (M:=M) one_pos zero_le_one hε 0 := by
  refine ⟨real_trial_mem one_pos zero_le_one hε (centered_energy_quadratic_poly 1 1 ε _ Y),?_⟩
  refine (real_trial_orthogonal one_pos zero_le_one hε _).2 fun b hb => ?_
  obtain ⟨c,hc⟩ := pol0_const hb rfl
  simp only [hc]
  rw [integral_const_mul,exQuad_mean hε,mul_zero]

include hε in
/-- **Every vector of the degree-two grade is a centred exact quadratic** with a symmetric
coefficient. -/
theorem grade2_exTrial {u : H} (hu : u ∈ gibbsNextGrade (n:=n) (M:=M) one_pos zero_le_one hε 0) :
    ∃ Y : Matrix J J ℝ,Yᵀ=Y ∧ exTrial hε Y=u := by
  haveI := gibbs_probability (n:=n) (M:=M) one_pos zero_le_one hε
  obtain ⟨⟨f,hf⟩,rfl⟩ := hu.1
  have hf2 : Pol (0+2) f := hf
  obtain ⟨a,r,hr,e⟩ := energy_top_expansion (energyRoot n M ε) (energyRoot n M ε*gibbsCov n M 1 1 ε)
    (root_cov_root hε) hf2
  obtain ⟨c,hc⟩ := pol0_const hr rfl
  set C := Matrix.of fun i j => a ![i,j]
  set Y : Matrix J J ℝ := (1/2:ℝ) • (C+Cᵀ)
  have hY : Yᵀ=Y := by simp only [Y,transpose_smul,transpose_add,transpose_transpose,add_comm]
  have ef : ∀ x,f x=energyQuadratic (energyRoot n M ε) Y x+c := fun x => by
    rw [e,hc,energySlots_two,energyQuadratic_symmPart]
  -- orthogonality to the constants fixes `c`
  have o := (real_trial_orthogonal one_pos zero_le_one hε hf2.temperate).1 hu.2 (fun _ => 1)
    (ParityPolynomial.const 1)
  have hi := (physical_temperate_integrable (ν:=1) (g:=1) (ε:=ε) one_pos zero_le_one hε
    (energy_quadratic_poly (energyRoot n M ε) Y).temperate).1
  simp only [one_mul] at o
  have o' : (∫ x,energyQuadratic (energyRoot n M ε) Y x ∂G)+c=0 := by
    rw [← o,integral_congr_ae (Filter.Eventually.of_forall ef),integral_add hi (integrable_const _),
      integral_const]; simp
  have fe : f=exQuad ε Y := by
    funext x; rw [ef]; simp only [exQuad,centeredEnergyQuadratic]; linarith
  refine ⟨Y,hY,?_⟩
  subst fe
  rfl

/-! ### The degree-two part of `𝒦` on the sector stays in the sector -/

/-- The site-permutation action on coefficients. -/
def permC (σ : Site n M ≃ Site n M) (Y : Matrix J J ℝ) : Matrix J J ℝ :=
  Y.submatrix (coordPerm σ).symm (coordPerm σ).symm

theorem frob_permC (σ : Site n M ≃ Site n M) (A B : Matrix J J ℝ) :
    frob (permC σ A) (permC σ B)=frob A B := by
  unfold frob permC
  simp only [submatrix_apply]
  have h1 : ∀ i,(∑ j,A ((coordPerm σ).symm i) ((coordPerm σ).symm j)*B ((coordPerm σ).symm i) ((coordPerm σ).symm j))=
      ∑ j,A ((coordPerm σ).symm i) j*B ((coordPerm σ).symm i) j := fun i =>
    Equiv.sum_comp (coordPerm σ).symm (fun j => A ((coordPerm σ).symm i) j*B ((coordPerm σ).symm i) j)
  rw [Finset.sum_congr rfl fun i _ => h1 i]
  exact Equiv.sum_comp (coordPerm σ).symm (fun i => ∑ j,A i j*B i j)

omit [NeZero M] in
theorem permC_cancel (σ : Site n M ≃ Site n M) (Z : Matrix J J ℝ) :
    permC σ (Z.submatrix (coordPerm σ) (coordPerm σ))=Z := by
  ext a b; simp [permC]

theorem liouv_smul' (R : Matrix (Site n M) (Site n M) ℝ) (c : ℝ) (Y : Matrix J J ℝ) :
    liouv R (c • Y)=c • liouv R Y := by
  simp only [liouv,Matrix.mul_smul,Matrix.smul_mul,smul_add]

include hε in
theorem exQuad_lin (B B' : Matrix J J ℝ) (c : ℝ) (x : Ph) :
    exQuad ε (B+c • B') x=exQuad ε B x+c*exQuad ε B' x := by
  have hi (Z : Matrix J J ℝ) := (physical_temperate_integrable (ν:=1) (g:=1) (ε:=ε) one_pos zero_le_one hε
    (energy_quadratic_poly (energyRoot n M ε) Z).temperate).1
  simp only [exQuad,centeredEnergyQuadratic,energyQuadratic_add,energyQuadratic_smul]
  rw [integral_add (hi B) ((hi B').const_mul c),integral_const_mul]; ring

/-- The Gibbs pairing of two centred exact quadratics. -/
def qPair (A B : Matrix J J ℝ) : ℝ := ∫ x,exQuad ε A x*exQuad ε B x ∂G

include hε in
theorem qPair_lin (A B B' : Matrix J J ℝ) (c : ℝ) :
    qPair (ε:=ε) A (B+c • B')=qPair (ε:=ε) A B+c*qPair (ε:=ε) A B' := by
  have hi (Z Z' : Matrix J J ℝ) := (physical_temperate_integrable (ν:=1) (g:=1) (ε:=ε) one_pos zero_le_one hε
    ((exQuad_temperate (n:=n) (M:=M) ε Z).mul (exQuad_temperate ε Z'))).1
  unfold qPair
  simp only [exQuad_lin hε,mul_add]
  have i2 : Integrable (fun x => exQuad ε A x*(c*exQuad ε B' x)) G :=
    ((hi A B').const_mul c).congr (Filter.Eventually.of_forall fun x => by simp only [Pi.mul_apply]; ring)
  rw [integral_add (f:=fun x => exQuad ε A x*exQuad ε B x) (hi A B) i2,← integral_const_mul]
  congr 1; congr 1; funext x; ring

include hε in
theorem qPair_self_zero {D : Matrix J J ℝ} (hD : Dᵀ=D) (h : qPair (ε:=ε) D D=0) : D=0 := by
  have e : ‖exTrial hε D‖^2=0 := by
    rw [← real_inner_self_eq_norm_sq,exTrial,real_trial_inner]; exact h
  have z : exTrial hε D=realTrial one_pos zero_le_one hε (Function.HasTemperateGrowth.const (0:ℝ)) := by
    rw [show realTrial one_pos zero_le_one hε (Function.HasTemperateGrowth.const (0:ℝ))=0 from MemLp.toLp_zero _]
    exact norm_eq_zero.mp (pow_eq_zero_iff (n:=2) (by norm_num) |>.mp e)
  have f0 := real_trial_faithful one_pos zero_le_one hε _ _ z
  have q0 : exQuad ε (0 : Matrix J J ℝ)=fun _ => 0 := by
    funext x; simp [exQuad,centeredEnergyQuadratic,energyQuadratic]
  exact exQuad_inj hε hD (transpose_zero) (f0.trans q0.symm)

include hε in
/-- **One symmetry.** If the pairing of the degree-two vector `exTrial Y_g` with every centred
exact quadratic is the quadratic form `n(-2⟨Y,K_0Y'⟩+4⟨Π_fY,Y'⟩)` of a coefficient `Y'` with
`πY'=χY'`, then `πY_g=χY_g`. -/
theorem grade2_perm (σ : Site n M ≃ Site n M)
    (hG : ∀ f : Ph → ℝ,∫ x,f (phaseAct σ x) ∂G=∫ x,f x ∂G)
    (hW : ∀ s,faceW (Sum.inr (σ s))=faceW (Sum.inr s)) {χ : ℝ} (hχ : χ*χ=1)
    {Y' : Matrix J J ℝ} (hY' : permC σ Y'=χ • Y') {Yg : Matrix J J ℝ} (hYg : Ygᵀ=Yg)
    (hpair : ∀ Y : Matrix J J ℝ,Yᵀ=Y → qPair (ε:=ε) Y Yg=
      (n:ℝ)*(-2*frob Y (liouv (energyRoot n M ε) Y')+4*frob (faceProj Y) Y')) :
    permC σ Yg=χ • Yg := by
  set L := liouv (energyRoot n M ε) Y'
  have hR := energyRoot_site_perm σ hG
  have hL : L=χ • permC σ L := by
    have : permC σ L=χ • L := by
      unfold permC; rw [liouv_site_perm σ hR]; unfold permC at hY'; rw [hY',liouv_smul']
    rw [this,smul_smul,hχ,one_smul]
  have hY'' : Y'=χ • permC σ Y' := by rw [hY',smul_smul,hχ,one_smul]
  have frob_smul_r (A B : Matrix J J ℝ) (c : ℝ) : frob A (c • B)=c*frob A B := by
    simp only [frob,smul_apply,smul_eq_mul,Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  -- the form changes by `χ` under `π`
  have hΦ (Y : Matrix J J ℝ) : (n:ℝ)*(-2*frob Y L+4*frob (faceProj Y) Y')=
      χ*((n:ℝ)*(-2*frob (permC σ Y) L+4*frob (faceProj (permC σ Y)) Y')) := by
    have a1 : frob (permC σ Y) L=χ*frob Y L := by
      conv_lhs => rw [hL]
      rw [frob_smul_r,frob_permC]
    have a2 : frob (faceProj (permC σ Y)) Y'=χ*frob (faceProj Y) Y' := by
      unfold permC; rw [← faceProj_site_perm σ hW]
      conv_lhs => rw [hY'']
      rw [frob_smul_r]; exact congrArg (χ*·) (frob_permC σ _ _)
    rw [a1,a2]
    linear_combination (-(n:ℝ)*(-2*frob Y L+4*frob (faceProj Y) Y'))*hχ
  -- the pairing is invariant under `π`
  have hinv (A B : Matrix J J ℝ) : qPair (ε:=ε) (permC σ A) (permC σ B)=qPair (ε:=ε) A B := by
    unfold qPair permC
    rw [← exQuad_site_perm σ hG A,← exQuad_site_perm σ hG B]
    exact hG fun x => exQuad ε A x*exQuad ε B x
  have key : ∀ Z : Matrix J J ℝ,Zᵀ=Z → qPair (ε:=ε) Z (permC σ Yg+(-χ) • Yg)=0 := by
    intro Z hZ
    set Y := Z.submatrix (coordPerm σ) (coordPerm σ)
    have hY : Yᵀ=Y := by simp only [Y,transpose_submatrix,hZ]
    have eZ : permC σ Y=Z := permC_cancel σ Z
    rw [qPair_lin hε,← eZ,hinv,hpair Y hY,eZ,hpair Z hZ,hΦ Y,eZ]; ring
  set D := permC σ Yg+(-χ) • Yg
  have hD : Dᵀ=D := by
    simp only [D,permC,transpose_add,transpose_smul,transpose_submatrix,hYg]
  have := qPair_self_zero hε hD (key D hD)
  rw [← sub_eq_zero]; simpa [D,sub_eq_add_neg] using this

include hε in
/-- **The sector.** The same with `Y'` in the sector: `Y_g` is in the sector. -/
theorem grade2_sector {Y' : Matrix J J ℝ} (hY' : SectorSym Y') {Yg : Matrix J J ℝ} (hYg : Ygᵀ=Yg)
    (hpair : ∀ Y : Matrix J J ℝ,Yᵀ=Y → qPair (ε:=ε) Y Yg=
      (n:ℝ)*(-2*frob Y (liouv (energyRoot n M ε) Y')+4*frob (faceProj Y) Y')) : SectorSym Yg := by
  obtain ⟨-,h1,h2,h3⟩ := hY'
  refine ⟨hYg,fun c => ?_,fun b => ?_,?_⟩
  · have := grade2_perm hε (translSite c) (gibbs_transl_perm one_pos zero_le_one hε c) (fun s => rfl)
      (χ:=1) (by norm_num) (by rw [one_smul]; exact h1 c) hYg hpair
    rw [one_smul] at this; exact this
  · have := grade2_perm hε (reflSite b) (gibbs_refl_perm one_pos zero_le_one hε b)
      (fun s => by cases b <;> rfl) (χ:=1) (by norm_num) (by rw [one_smul]; exact h2 b) hYg hpair
    rw [one_smul] at this; exact this
  · have := grade2_perm hε mirrorSite (gibbs_mirror_perm one_pos zero_le_one hε) faceW_mirror
      (χ:=-1) (by norm_num) (by rw [neg_one_smul]; exact h3) hYg hpair
    rw [neg_one_smul] at this; exact this

end
end SlabHeat3D
