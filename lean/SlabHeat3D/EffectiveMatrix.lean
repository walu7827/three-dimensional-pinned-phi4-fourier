import SlabHeat3D.PhysicalEnergyAscent
import SlabHeat3D.FourthHarmonicFlow
import SlabHeat3D.GibbsFaithful
import SlabHeat3D.TransitSource
import SlabHeat3D.GradeVectors
import SlabHeat3D.TransitTrial

/-! # M3: the quadratic matrix `K_e` of the paper

Paper, appendix "Construction of the microscopic polynomial", subsection
"The quadratic matrix":

* work in the symmetry sector of `B`: even under the global sign change,
  odd under the normal mirror, invariant under transverse translations and
  coordinate reflections (for quadratic polynomials the global sign is
  automatic);
* `O₂` realizes a symmetric coefficient `C` in the Hartree energy
  coordinates `y=(H_*^{1/2}q,p)` as `C[y,y]` minus its Gibbs mean;
* `K_e = Π₂ 𝒦|_{Π₂} + nε² O₂ D_n O₂⁻¹` with `𝒦=-nL` and
  `D_n=∫₀ⁿ R₂^* e^{uC₄} R₂ du`; the projection and the adjoint use `μ`.

This file builds these objects on the original slab.
-/

namespace SlabHeat3D
open MeasureTheory Matrix Function
open scoped Matrix BigOperators InnerProductSpace
noncomputable section
variable {n M : ℕ} [NeZero M]

/-! ### Lattice symmetries and the symmetry sector -/

/-- Transverse translation. -/
def shiftSite (a : Face M) (s : Site n M) : Site n M := (s.1,s.2+a)
/-- Reflection of one transverse coordinate. -/
def reflectSite (b : Bool) (s : Site n M) : Site n M :=
  (s.1,if b then (-s.2.1,s.2.2) else (s.2.1,-s.2.2))
/-- Action of a site map on phase space. -/
def phaseAct (σ : Site n M → Site n M) (x : Phase n M) : Phase n M := (x.1 ∘ σ,x.2 ∘ σ)

/-- The symmetry sector of the heat source `B`: invariant under transverse
translations and coordinate reflections, odd under the normal mirror. -/
def InSector (f : Phase n M → ℝ) : Prop :=
  (∀ a, f ∘ phaseAct (shiftSite a)=f) ∧ (∀ b, f ∘ phaseAct (reflectSite b)=f) ∧
    f ∘ phaseAct (mirrorSite : Site n M → Site n M)=-f


omit [NeZero M] in
theorem inSector_zero : InSector (fun _ : Phase n M => (0:ℝ)) := by
  refine ⟨fun _ => rfl,fun _ => rfl,?_⟩; funext x; simp


omit [NeZero M] in
theorem inSector_add {f k : Phase n M → ℝ} (hf : InSector f) (hk : InSector k) :
    InSector (fun x => f x+k x) := by
  obtain ⟨f1,f2,f3⟩ := hf; obtain ⟨k1,k2,k3⟩ := hk
  refine ⟨fun a => ?_,fun b => ?_,?_⟩
  · funext x; exact congrArg₂ (·+·) (congrFun (f1 a) x) (congrFun (k1 a) x)
  · funext x; exact congrArg₂ (·+·) (congrFun (f2 b) x) (congrFun (k2 b) x)
  · funext x
    have e1 := congrFun f3 x; have e2 := congrFun k3 x
    simp only [Function.comp_apply,Pi.neg_apply] at e1 e2 ⊢; rw [e1,e2]; ring


omit [NeZero M] in
theorem inSector_smul {f : Phase n M → ℝ} (c : ℝ) (hf : InSector f) : InSector (fun x => c*f x) := by
  obtain ⟨f1,f2,f3⟩ := hf
  refine ⟨fun a => ?_,fun b => ?_,?_⟩
  · funext x; exact congrArg (c*·) (congrFun (f1 a) x)
  · funext x; exact congrArg (c*·) (congrFun (f2 b) x)
  · funext x
    have e1 := congrFun f3 x
    simp only [Function.comp_apply,Pi.neg_apply] at e1 ⊢; rw [e1]; ring

/-! ### Linearity and injectivity of `O₂` -/

local notation "J" => SlabCoord (Site n M)

theorem energyQuadratic_add (U : Matrix (Site n M) (Site n M) ℝ) (C D : Matrix J J ℝ) (x : Phase n M) :
    energyQuadratic U (C+D) x=energyQuadratic U C x+energyQuadratic U D x := by
  simp only [energyQuadratic,Matrix.add_apply,add_mul,Finset.sum_add_distrib]

theorem energyQuadratic_smul (U : Matrix (Site n M) (Site n M) ℝ) (c : ℝ) (C : Matrix J J ℝ) (x : Phase n M) :
    energyQuadratic U (c • C) x=c*energyQuadratic U C x := by
  simp only [energyQuadratic,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "G" => gibbs n M ν g ε
local notation "U" => hartreeEnergyRoot n M hν hg hε hs

theorem physicalO2_temperate (C : Matrix J J ℝ) : HasTemperateGrowth (physicalO2 hν hg hε hs C) :=
  (physical_O2_exact_grade hν hg hε hs C).1.temperate

theorem energyQuadratic_integrable (C : Matrix J J ℝ) : Integrable (energyQuadratic U C) G :=
  (physical_temperate_integrable hν hg hε (energy_quadratic_poly U C).temperate).1

theorem physicalO2_add (C D : Matrix J J ℝ) :
    physicalO2 hν hg hε hs (C+D)=fun x => physicalO2 hν hg hε hs C x+physicalO2 hν hg hε hs D x := by
  funext x
  simp only [physicalO2,centeredEnergyQuadratic,energyQuadratic_add]
  rw [integral_add (energyQuadratic_integrable hν hg hε hs C) (energyQuadratic_integrable hν hg hε hs D)]
  ring

theorem physicalO2_smul (c : ℝ) (C : Matrix J J ℝ) :
    physicalO2 hν hg hε hs (c • C)=fun x => c*physicalO2 hν hg hε hs C x := by
  funext x
  simp only [physicalO2,centeredEnergyQuadratic,energyQuadratic_smul]
  rw [integral_const_mul]; ring

theorem real_trial_congr {f k : Phase n M → ℝ} (hf : HasTemperateGrowth f) (hk : HasTemperateGrowth k)
    (e : f=k) : realTrial hν hg hε hf=realTrial hν hg hε hk := by subst e; rfl

theorem real_trial_add' {f k : Phase n M → ℝ} (hf : HasTemperateGrowth f) (hk : HasTemperateGrowth k) :
    realTrial hν hg hε (hf.add hk)=realTrial hν hg hε hf+realTrial hν hg hε hk :=
  MemLp.toLp_add _ _

theorem real_trial_smul' {f : Phase n M → ℝ} (c : ℝ) (hf : HasTemperateGrowth f) :
    realTrial hν hg hε ((HasTemperateGrowth.const c).mul hf)=c • realTrial hν hg hε hf := by
  unfold realTrial
  rw [← MemLp.toLp_const_smul]; rfl

/-- `O₂` as a linear map into the Gibbs `L²` space. -/
def o2Lin : Matrix J J ℝ →ₗ[ℝ] Lp ℝ 2 G where
  toFun C := realTrial hν hg hε (physicalO2_temperate hν hg hε hs C)
  map_add' C D := by
    rw [real_trial_congr hν hg hε _ ((physicalO2_temperate hν hg hε hs C).add (physicalO2_temperate hν hg hε hs D))
      (physicalO2_add hν hg hε hs C D),real_trial_add']
  map_smul' c C := by
    rw [real_trial_congr hν hg hε _ ((HasTemperateGrowth.const c).mul (physicalO2_temperate hν hg hε hs C))
      (physicalO2_smul hν hg hε hs c C),real_trial_smul']; rfl

/-- Symmetric coefficients whose realization lies in the symmetry sector. -/
def sectorCoeff : Submodule ℝ (Matrix J J ℝ) where
  carrier := {C | Cᵀ=C ∧ InSector (physicalO2 hν hg hε hs C)}
  add_mem' {C D} hC hD := by
    refine ⟨by rw [transpose_add,hC.1,hD.1],?_⟩
    rw [physicalO2_add]; exact inSector_add hC.2 hD.2
  zero_mem' := by
    refine ⟨transpose_zero,?_⟩
    have : physicalO2 hν hg hε hs (0:Matrix J J ℝ)=fun _ => (0:ℝ) := by
      have h := physicalO2_smul hν hg hε hs 0 (0:Matrix J J ℝ)
      rw [zero_smul] at h; rw [h]; funext x; ring
    rw [this]; exact inSector_zero
  smul_mem' c C hC := by
    refine ⟨by rw [transpose_smul,hC.1],?_⟩
    rw [physicalO2_smul]; exact inSector_smul c hC.2

/-- The energy chart is onto. -/
theorem energyChart_surjective (y : J → ℝ) :
    ∃ x : Phase n M, energyChart (hartreeEnergyRoot n M hν hg hε hs) x=y := by
  obtain ⟨_,h2,_⟩ := physical_energy_root_inverse (n:=n) (M:=M) hν hg hε hs
  refine ⟨(U⁻¹ *ᵥ (y ∘ Sum.inl),y ∘ Sum.inr),?_⟩
  funext a
  rcases a with i|i
  · simp [energyChart,mulVec_mulVec,h2]
  · simp [energyChart]

/-- A symmetric quadratic form vanishing everywhere has zero coefficients. -/
theorem symmetric_quadratic_zero {K : Type*} [Fintype K] [DecidableEq K] {C : Matrix K K ℝ} (hC : Cᵀ=C)
    (h : ∀ y : K → ℝ, (∑ a,∑ b,C a b*(y a*y b))=0) : C=0 := by
  let Q := fun y : K → ℝ => ∑ a,∑ b,C a b*(y a*y b)
  have pol (y z : K → ℝ) : Q (y+z)=Q y+Q z+2*∑ a,∑ b,C a b*(y a*z b) := by
    have sw : (∑ a,∑ b,C a b*(z a*y b))=∑ a,∑ b,C a b*(y a*z b) := by
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _
      have := congrFun (congrFun hC a) b; simp only [transpose_apply] at this; rw [← this]; ring
    simp only [Q,Pi.add_apply]
    rw [two_mul]; nth_rewrite 2 [← sw]
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _; ring
  ext a b
  have e := pol (Pi.single a 1) (Pi.single b 1)
  simp only [Q,h] at e
  simp only [Pi.single_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true] at e
  simp only [Matrix.zero_apply]; linarith

theorem o2Lin_injective_on {C : Matrix J J ℝ} (hC : Cᵀ=C) (h : o2Lin hν hg hε hs C=0) : C=0 := by
  have z : realTrial hν hg hε (physicalO2_temperate hν hg hε hs C)=
      realTrial hν hg hε (HasTemperateGrowth.const (0:ℝ)) := by
    rw [show realTrial hν hg hε (HasTemperateGrowth.const (0:ℝ))=0 from MemLp.toLp_zero _]
    exact h
  have f0 := real_trial_faithful hν hg hε _ _ z
  -- the centered quadratic vanishes identically, hence so does the quadratic
  have q0 (x : Phase n M) : energyQuadratic U C x=0 := by
    have hx := congrFun f0 x
    have h0 := congrFun f0 0
    simp only [physicalO2,centeredEnergyQuadratic] at hx h0
    have e0 : energyQuadratic U C 0=0 := by
      simp [energyQuadratic,energyChart]
    linarith
  apply symmetric_quadratic_zero hC
  intro y
  obtain ⟨x,hx⟩ := energyChart_surjective hν hg hε hs y
  have := q0 x
  simpa only [energyQuadratic,hx] using this


/-! ### Linearity of the generator on smooth tests -/

omit hν hg hε hs in
theorem dir_add_apply {f k : Phase n M → ℝ} (hf : HasTemperateGrowth f) (hk : HasTemperateGrowth k)
    (v x : Phase n M) :
    fderiv ℝ (fun y => f y+k y) x v=fderiv ℝ f x v+fderiv ℝ k x v := by
  rw [fderiv_fun_add (hf.1.differentiable (by simp) x) (hk.1.differentiable (by simp) x)]; rfl

omit hν hg hε hs in
theorem dir_smul_apply {f : Phase n M → ℝ} (c : ℝ) (hf : HasTemperateGrowth f) (v x : Phase n M) :
    fderiv ℝ (fun y => c*f y) x v=c*fderiv ℝ f x v := by
  rw [fderiv_const_mul (hf.1.differentiable (by simp) x)]; rfl

omit hν hg hε hs in
theorem generator_add' (ν' g' ε' d : ℝ) {f k : Phase n M → ℝ} (hf : HasTemperateGrowth f)
    (hk : HasTemperateGrowth k) (x : Phase n M) :
    generator ν' g' ε' d (fun y => f y+k y) x=generator ν' g' ε' d f x+generator ν' g' ε' d k x := by
  have mD (s : Site n M) : momentumD s (fun y => f y+k y)=fun y => momentumD s f y+momentumD s k y := by
    funext y; exact dir_add_apply hf hk _ y
  have mD2 (s : Site n M) (y : Phase n M) : momentumD s (momentumD s (fun y => f y+k y)) y=
      momentumD s (momentumD s f) y+momentumD s (momentumD s k) y := by
    rw [mD]; exact dir_add_apply (phase_direction_temperate hf _) (phase_direction_temperate hk _) _ y
  have pD (s : Site n M) (y : Phase n M) : positionD s (fun y => f y+k y) y=positionD s f y+positionD s k y :=
    dir_add_apply hf hk _ y
  have mD1 (s : Site n M) (y : Phase n M) : momentumD s (fun y => f y+k y) y=momentumD s f y+momentumD s k y :=
    congrFun (mD s) y
  simp only [generator,hamiltonDrift,reservoir,pD,mD1,mD2]
  simp only [mul_add,add_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,mul_sub,sub_mul]
  ring

omit hν hg hε hs in
theorem generator_smul' (ν' g' ε' d c : ℝ) {f : Phase n M → ℝ} (hf : HasTemperateGrowth f) (x : Phase n M) :
    generator ν' g' ε' d (fun y => c*f y) x=c*generator ν' g' ε' d f x := by
  have mD (s : Site n M) : momentumD s (fun y => c*f y)=fun y => c*momentumD s f y := by
    funext y; exact dir_smul_apply c hf _ y
  have mD2 (s : Site n M) (y : Phase n M) : momentumD s (momentumD s (fun y => c*f y)) y=
      c*momentumD s (momentumD s f) y := by
    rw [mD]; exact dir_smul_apply c (phase_direction_temperate hf _) _ y
  have pD (s : Site n M) (y : Phase n M) : positionD s (fun y => c*f y) y=c*positionD s f y :=
    dir_smul_apply c hf _ y
  have mD1 (s : Site n M) (y : Phase n M) : momentumD s (fun y => c*f y) y=c*momentumD s f y :=
    congrFun (mD s) y
  simp only [generator,hamiltonDrift,reservoir,pD,mD1,mD2]
  simp only [mul_add,Finset.mul_sum,mul_sub]
  congr 1; congr 1
  all_goals (apply Finset.sum_congr rfl; intro i _; ring)

theorem transitK_O2_temperate (C : Matrix J J ℝ) :
    HasTemperateGrowth (transitK ν g ε (physicalO2 hν hg hε hs C)) :=
  (physical_transitK_degree ν g ε (physical_O2_exact_grade hν hg hε hs C).1).temperate

/-- `𝒦 O₂` as a linear map into the Gibbs `L²` space, `𝒦=-nL`. -/
def kO2Lin : Matrix J J ℝ →ₗ[ℝ] Lp ℝ 2 G where
  toFun C := realTrial hν hg hε (transitK_O2_temperate hν hg hε hs C)
  map_add' C D := by
    have e : transitK ν g ε (physicalO2 hν hg hε hs (C+D))=
        fun x => transitK ν g ε (physicalO2 hν hg hε hs C) x+transitK ν g ε (physicalO2 hν hg hε hs D) x := by
      funext x; rw [physicalO2_add]; unfold transitK
      rw [generator_add' _ _ _ _ (physicalO2_temperate hν hg hε hs C) (physicalO2_temperate hν hg hε hs D)]; ring
    rw [real_trial_congr hν hg hε _ ((transitK_O2_temperate hν hg hε hs C).add
      (transitK_O2_temperate hν hg hε hs D)) e,real_trial_add']
  map_smul' c C := by
    have e : transitK ν g ε (physicalO2 hν hg hε hs (c • C))=
        fun x => c*transitK ν g ε (physicalO2 hν hg hε hs C) x := by
      funext x; rw [physicalO2_smul]; unfold transitK
      rw [generator_smul' _ _ _ _ _ (physicalO2_temperate hν hg hε hs C)]; ring
    rw [real_trial_congr hν hg hε _ ((HasTemperateGrowth.const c).mul
      (transitK_O2_temperate hν hg hε hs C)) e,real_trial_smul']; rfl

/-! ### Linearity of the return matrix `D_n` -/


theorem cubicTensorSlot_add (A : Matrix (Site n M) (Site n M) ℝ) (C D : Matrix J J ℝ) (t : FourSlots J) :
    cubicTensorSlot A (C+D) t=cubicTensorSlot A C t+cubicTensorSlot A D t := by
  simp only [cubicTensorSlot,Matrix.add_apply,mul_add,Finset.sum_add_distrib]

theorem cubicTensorSlot_smul (A : Matrix (Site n M) (Site n M) ℝ) (c : ℝ) (C : Matrix J J ℝ) (t : FourSlots J) :
    cubicTensorSlot A (c • C) t=c*cubicTensorSlot A C t := by
  simp only [cubicTensorSlot,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _; ring

theorem energyR2_add (A : Matrix (Site n M) (Site n M) ℝ) (C D : Matrix J J ℝ) :
    energyR2 A (C+D)=energyR2 A C+energyR2 A D := by
  funext t; simp only [energyR2,cubicTensorSlot_add,Pi.add_apply]; ring

theorem energyR2_smul (A : Matrix (Site n M) (Site n M) ℝ) (c : ℝ) (C : Matrix J J ℝ) :
    energyR2 A (c • C)=c • energyR2 A C := by
  funext t; simp only [energyR2,cubicTensorSlot_smul,Pi.smul_apply,smul_eq_mul]; ring

theorem threePositionContraction_add (A : Matrix (Site n M) (Site n M) ℝ) (F K : FourSlots J → ℝ) (d : J)
    (i : Site n M) :
    threePositionContraction A (F+K) d i=threePositionContraction A F d i+threePositionContraction A K d i := by
  simp only [threePositionContraction,Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem threePositionContraction_smul (A : Matrix (Site n M) (Site n M) ℝ) (c : ℝ) (F : FourSlots J → ℝ) (d : J)
    (i : Site n M) :
    threePositionContraction A (c • F) d i=c*threePositionContraction A F d i := by
  simp only [threePositionContraction,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro e _; ring

theorem energyR2Adjoint_add (A : Matrix (Site n M) (Site n M) ℝ) (F K : FourSlots J → ℝ) :
    energyR2Adjoint A (F+K)=energyR2Adjoint A F+energyR2Adjoint A K := by
  ext a b
  rcases a with a|a <;> rcases b with b|b <;>
    simp only [energyR2Adjoint,momentumColumnReturn,threePositionContraction_add,Matrix.add_apply,
      Sum.elim_inl,Sum.elim_inr] <;> ring

theorem energyR2Adjoint_smul (A : Matrix (Site n M) (Site n M) ℝ) (c : ℝ) (F : FourSlots J → ℝ) :
    energyR2Adjoint A (c • F)=c • energyR2Adjoint A F := by
  ext a b
  rcases a with a|a <;> rcases b with b|b <;>
    simp only [energyR2Adjoint,momentumColumnReturn,threePositionContraction_smul,Matrix.smul_apply,
      smul_eq_mul,Sum.elim_inl,Sum.elim_inr] <;> ring

theorem fourthHarmonicFlow_add (V : Matrix (Site n M) (Site n M) ℝ) (t : ℝ) (F K : FourSlots J → ℝ) :
    fourthHarmonicFlow V t (F+K)=fourthHarmonicFlow V t F+fourthHarmonicFlow V t K :=
  map_add _ _ _


theorem fourthHarmonicFlow_smul (V : Matrix (Site n M) (Site n M) ℝ) (t c : ℝ) (F : FourSlots J → ℝ) :
    fourthHarmonicFlow V t (c • F)=c • fourthHarmonicFlow V t F :=
  map_smul _ _ _


theorem return_integrand_continuous (V A : Matrix (Site n M) (Site n M) ℝ) (F : FourSlots J → ℝ) (a b : J) :
    Continuous fun t => energyR2Adjoint A (fourthHarmonicFlow V t F) a b := by
  have hc : Continuous fun t => fourthHarmonicFlow V t F :=
    continuous_iff_continuousAt.mpr fun t => (fourth_harmonic_flow_derivative V F t).continuousAt
  have hτ (τ : FourSlots J) : Continuous fun t => fourthHarmonicFlow V t F τ := (continuous_apply τ).comp hc
  rcases a with a|a <;> rcases b with b|b <;>
    (simp only [energyR2Adjoint,momentumColumnReturn,threePositionContraction,Sum.elim_inl,Sum.elim_inr]
     fun_prop)

theorem physicalFourthReturn_add (C D : Matrix J J ℝ) :
    physicalFourthReturn hν hg hε hs (C+D)=physicalFourthReturn hν hg hε hs C+physicalFourthReturn hν hg hε hs D := by
  ext a b
  simp only [physicalFourthReturn,Matrix.add_apply,energyR2_add,fourthHarmonicFlow_add,energyR2Adjoint_add]
  exact intervalIntegral.integral_add ((return_integrand_continuous _ _ _ a b).intervalIntegrable _ _)
    ((return_integrand_continuous _ _ _ a b).intervalIntegrable _ _)

theorem physicalFourthReturn_smul (c : ℝ) (C : Matrix J J ℝ) :
    physicalFourthReturn hν hg hε hs (c • C)=c • physicalFourthReturn hν hg hε hs C := by
  ext a b
  simp only [physicalFourthReturn,Matrix.smul_apply,energyR2_smul,fourthHarmonicFlow_smul,
    energyR2Adjoint_smul,smul_eq_mul]
  exact intervalIntegral.integral_const_mul _ _

/-- `D_n` as a linear map on coefficients. -/
def dnLin : Matrix J J ℝ →ₗ[ℝ] Matrix J J ℝ where
  toFun := physicalFourthReturn hν hg hε hs
  map_add' := physicalFourthReturn_add hν hg hε hs
  map_smul' := physicalFourthReturn_smul hν hg hε hs

/-! ### The space `Π₂` in the sector and the matrix `K_e` -/

local notation "SC" => sectorCoeff (n:=n) (M:=M) hν hg hε hs

/-- `O₂` restricted to sector coefficients. -/
def o2Sector : SC →ₗ[ℝ] Lp ℝ 2 G :=
  (o2Lin (n:=n) (M:=M) hν hg hε hs).comp (SC).subtype

theorem o2Sector_injective : Injective (o2Sector (n:=n) (M:=M) hν hg hε hs) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro C h
  exact Subtype.ext (o2Lin_injective_on hν hg hε hs C.2.1 h)

/-- The degree-two Gibbs space of the symmetry sector, `Π₂ L²(μ)` in the sector. -/
def quadSpace : Submodule ℝ (Lp ℝ 2 G) := LinearMap.range (o2Sector (n:=n) (M:=M) hν hg hε hs)

local notation "Q2" => quadSpace (n:=n) (M:=M) hν hg hε hs

instance : FiniteDimensional ℝ (Q2) := LinearMap.finiteDimensional_range _

/-- `O₂` as an isomorphism of sector coefficients onto `quadSpace`. -/
def o2Equiv : SC ≃ₗ[ℝ] Q2 :=
  LinearEquiv.ofInjective _ (o2Sector_injective (n:=n) (M:=M) hν hg hε hs)

/-- **The quadratic matrix** `K_e=Π₂𝒦|_{Π₂}+nε²O₂D_nO₂⁻¹` on the sector, as an
operator on `quadSpace` with the Gibbs inner product. The orthogonal
projection is taken in `L²(μ)`. -/
def effectiveMatrix : Q2 →L[ℝ] Q2 :=
  LinearMap.toContinuousLinearMap
    (((Q2).orthogonalProjection : Lp ℝ 2 G →L[ℝ] Q2).toLinearMap ∘ₗ
      (kO2Lin (n:=n) (M:=M) hν hg hε hs+((n:ℝ)*ε^2) • ((o2Lin (n:=n) (M:=M) hν hg hε hs) ∘ₗ dnLin hν hg hε hs)) ∘ₗ
        (SC).subtype ∘ₗ (o2Equiv (n:=n) (M:=M) hν hg hε hs).symm.toLinearMap)


/-! ### The heat source `B` lies in the sector space -/

/-- Face weight of the source coefficient: `+1` on the left face, `-1` on the right. -/
def sourceWeight (s : Site n M) : ℝ :=
  Real.sqrt ((n:ℝ)/area M)/2*((if s.1=0 then 1 else 0)-(if s.1=Fin.last n then 1 else 0))

/-- The coefficient of `B` in energy coordinates (momenta are unchanged). -/
def sourceCoeff : Matrix J J ℝ := fun a b =>
  match a,b with
  | Sum.inr s,Sum.inr s' => if s=s' then sourceWeight s else 0
  | _,_ => 0

omit hν hg hε hs in
theorem sourceCoeff_symm : (sourceCoeff (n:=n) (M:=M))ᵀ=sourceCoeff := by
  ext a b
  rcases a with a|a <;> rcases b with b|b <;> simp only [sourceCoeff,transpose_apply]
  by_cases h : b=a
  · subst h; rfl
  · rw [if_neg h,if_neg (Ne.symm h)]

omit hν hg hε hs in
theorem face_sum_left (f : Site n M → ℝ) :
    (∑ s : Site n M, (if s.1=0 then f s else 0))=∑ a : Face M, f (left a) := by
  rw [Fintype.sum_prod_type]
  calc (∑ i : Fin (n+1), ∑ a : Face M, (if (i,a).1=0 then f (i,a) else 0))
      = ∑ i : Fin (n+1), (if i=0 then ∑ a : Face M, f (i,a) else 0) := by
        apply Finset.sum_congr rfl; intro i _; split_ifs with h <;> simp [h]
    _ = ∑ a : Face M, f (left a) := by rw [Finset.sum_ite_eq']; simp [left]

omit hν hg hε hs in
theorem face_sum_right (f : Site n M → ℝ) :
    (∑ s : Site n M, (if s.1=Fin.last n then f s else 0))=∑ a : Face M, f (right a) := by
  rw [Fintype.sum_prod_type]
  calc (∑ i : Fin (n+1), ∑ a : Face M, (if (i,a).1=Fin.last n then f (i,a) else 0))
      = ∑ i : Fin (n+1), (if i=Fin.last n then ∑ a : Face M, f (i,a) else 0) := by
        apply Finset.sum_congr rfl; intro i _; split_ifs with h <;> simp [h]
    _ = ∑ a : Face M, f (right a) := by rw [Finset.sum_ite_eq']; simp [right]

omit hν hg hε hs in
theorem energyQuadratic_source (V : Matrix (Site n M) (Site n M) ℝ) (x : Phase n M) :
    energyQuadratic V sourceCoeff x=transitSource x := by
  have e1 : energyQuadratic V sourceCoeff x=∑ s : Site n M, sourceWeight s*x.2 s^2 := by
    simp only [energyQuadratic,Fintype.sum_sum_type,sourceCoeff,zero_mul,Finset.sum_const_zero,
      zero_add,ite_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true,energyChart,Sum.elim_inr]
    apply Finset.sum_congr rfl; intro s _; ring
  rw [e1,transitSource,sigma]
  simp only [sourceWeight,mul_sub,sub_mul,Finset.sum_sub_distrib,mul_ite,mul_one,mul_zero,ite_mul,zero_mul]
  rw [face_sum_left (fun s => Real.sqrt ((n:ℝ)/area M)/2*x.2 s^2),
    face_sum_right (fun s => Real.sqrt ((n:ℝ)/area M)/2*x.2 s^2)]
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ]
  ring

include hν hg hε in
theorem transitSource_mean : (∫ x,transitSource x ∂G)=0 := by
  letI := gibbs_probability (n:=n) (M:=M) hν hg hε
  have a (i : Site n M) : Integrable (fun x : Phase n M => x.2 i^2) G :=
    (physical_temperate_integrable hν hg hε ((phase_momentum_temperate i).pow 2)).1
  have b (i : Site n M) : Integrable (fun x : Phase n M => x.2 i^2-1) G := (a i).sub (integrable_const _)
  have k (f : Face M → Site n M) : (∫ x : Phase n M,∑ j,(x.2 (f j)^2-1) ∂G)=0 := by
    rw [integral_finset_sum _ (fun j _ => b (f j))]
    exact Finset.sum_eq_zero fun j _ => by rw [integral_sub (a _) (integrable_const _),
      gibbs_momentum_unit hν hg hε,integral_const,probReal_univ,one_smul,sub_self]
  unfold transitSource sigma
  rw [integral_const_mul,integral_div,integral_sub (integrable_finset_sum _ (fun j _ => b (left j)))
    (integrable_finset_sum _ (fun j _ => b (right j))),k,k,sub_self,zero_div,mul_zero]

theorem physicalO2_source : physicalO2 hν hg hε hs (sourceCoeff (n:=n) (M:=M))=transitSource := by
  funext x
  simp only [physicalO2,centeredEnergyQuadratic,energyQuadratic_source]
  rw [transitSource_mean hν hg hε,sub_zero]

omit hν hg hε hs in
theorem transitSource_inSector : InSector (transitSource (n:=n) (M:=M)) := by
  refine ⟨fun a => ?_,fun b => ?_,?_⟩
  · funext x
    simp only [Function.comp_apply,transitSource,sigma,phaseAct]
    congr 2; congr 1
    · exact Fintype.sum_equiv (Equiv.addRight a) _ _ (fun c => by simp [shiftSite,left])
    · exact Fintype.sum_equiv (Equiv.addRight a) _ _ (fun c => by simp [shiftSite,right])
  · funext x
    simp only [Function.comp_apply,transitSource,sigma,phaseAct]
    let e : Face M ≃ Face M := if b then (Equiv.neg (ZMod M)).prodCongr (Equiv.refl _)
      else (Equiv.refl _).prodCongr (Equiv.neg (ZMod M))
    congr 2; congr 1
    · exact Fintype.sum_equiv e _ _ (fun c => by cases b <;> simp [e,reflectSite,left,Prod.map])
    · exact Fintype.sum_equiv e _ _ (fun c => by cases b <;> simp [e,reflectSite,right,Prod.map])
  · funext x
    simp only [Function.comp_apply,transitSource,sigma,phaseAct,Pi.neg_apply]
    have hl (a : Face M) : (mirrorSite : Site n M → Site n M) (left a)=right a := by
      simp [mirrorSite,left,right]
    have hr (a : Face M) : (mirrorSite : Site n M → Site n M) (right a)=left a := by
      simp [mirrorSite,left,right]
    simp only [hl,hr]; ring

theorem sourceCoeff_mem : sourceCoeff ∈ sectorCoeff (n:=n) (M:=M) hν hg hε hs :=
  ⟨sourceCoeff_symm,by rw [physicalO2_source]; exact transitSource_inSector⟩

/-- The heat source `B=√(n/M²)σ` as an element of the sector space. -/
def sourceVec : quadSpace (n:=n) (M:=M) hν hg hε hs :=
  o2Equiv (n:=n) (M:=M) hν hg hε hs ⟨sourceCoeff (n:=n) (M:=M),sourceCoeff_mem hν hg hε hs⟩

theorem sourceVec_val :
    (sourceVec (n:=n) (M:=M) hν hg hε hs : Lp ℝ 2 G)=realTrial hν hg hε (transit_source_temperate (n:=n) (M:=M)) := by
  change realTrial hν hg hε (physicalO2_temperate hν hg hε hs sourceCoeff)=_
  exact real_trial_congr hν hg hε _ _ (physicalO2_source hν hg hε hs)

end

/-! ### The statement (stable) -/

set_option backward.isDefEq.respectTransparency false

/-- **Estimate (stable)** of the paper, for the original model with unit
pinning and spring (`ν=g=1`): along any sequence with `n→∞`,
`c ≤ M/n ≤ C` and `nε²→ℓ`, for all large indices `K_e` is invertible on the
symmetry sector and `‖K_e⁻¹‖+‖K_e⁻¹B‖ ≤ C_ℓ`. -/
def StableEstimate (ℓ : ℝ) : Prop :=
  ∀ (nS MS : ℕ → ℕ) [∀ k, NeZero (MS k)] (εS : ℕ → ℝ) (a b : ℝ) (_ : 0<a)
    (_ : Filter.Tendsto nS Filter.atTop Filter.atTop)
    (_ : ∀ k, a*(nS k:ℝ) ≤ MS k ∧ (MS k:ℝ) ≤ b*nS k) (hε : ∀ k, 0 ≤ εS k)
    (_ : Filter.Tendsto (fun k => (nS k:ℝ)*εS k^2) Filter.atTop (nhds ℓ)),
    ∃ C : ℝ, ∀ᶠ k in Filter.atTop, ∀ hs : 3*εS k<(1:ℝ)^4,
      ∃ S : quadSpace (n:=nS k) (M:=MS k) one_pos zero_le_one (hε k) hs →L[ℝ]
          quadSpace (n:=nS k) (M:=MS k) one_pos zero_le_one (hε k) hs,
        (effectiveMatrix (n:=nS k) (M:=MS k) one_pos zero_le_one (hε k) hs).comp S=ContinuousLinearMap.id ℝ _ ∧
        S.comp (effectiveMatrix (n:=nS k) (M:=MS k) one_pos zero_le_one (hε k) hs)=ContinuousLinearMap.id ℝ _ ∧
        ‖S‖+‖S (sourceVec (n:=nS k) (M:=MS k) one_pos zero_le_one (hε k) hs)‖ ≤ C

end SlabHeat3D
