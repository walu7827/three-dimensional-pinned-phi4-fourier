import SlabHeat3D.M4Grade2
import SlabHeat3D.M4Concrete
import SlabHeat3D.PhysicalEnergyAscent

/-!
# M4: `D_F=-nεO_4𝖱_2O_2^{-1}F-b_0O_2D_nO_2^{-1}F`

technical.tex, end of the proof of (weak): "On the left the first source and the full quadratic
descent give `-⟨x,D_F⟩∫χ`, since `D_F=-nεO_4𝖱_2O_2^{-1}F-b_0O_2D_nO_2^{-1}F`."

In Lean `D_F=𝒦F-K_eF` (`WeakAt`), `K_e=Π_{Q_2}(𝒦+b_0O_2D_n)` on the sector space `Q_2`. Here
(`ν=g=1`):
* `𝒦F` has mean zero (`transitK_mean`, the constant pairs to zero in the quadratic form);
* the degree-`≤2` part of `𝒦F` lies in the sector space (`kP2_mem`): it is a centred exact
  quadratic (`grade2_exTrial`) whose pairing with every centred exact quadratic is the form of
  `exact_quad_form`, so it inherits the symmetries (`grade2_sector`);
* hence `𝒦F-Π_{Q_2}𝒦F` is the degree-four grade of `𝒦F`, which is `-nεO_4𝖱_2C`
  (`physical_energy_quadratic_ascent`), and
  `D_F=-nεO_4𝖱_2C-b_0Π_{Q_2}O_2D_nC` with `F=O_2C` (`dF_eq`).
-/

namespace SlabHeat3D
open MeasureTheory Matrix Finset EulerSum Function
open scoped InnerProductSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M] {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<(1:ℝ)^4)
local notation "Ph" => Phase n M
local notation "Pol" => ParityPolynomial (Phase n M)
local notation "J" => SlabCoord (Site n M)
local notation "G" => gibbs n M 1 1 ε
local notation "H" => Lp ℝ 2 (gibbs n M 1 1 ε)
local notation "PS" => gibbsPolynomialSpace (n:=n) (M:=M) one_pos zero_le_one hε
local notation "Q2" => quadSpace (n:=n) (M:=M) one_pos zero_le_one hε hs
local notation "v" => realTrial one_pos zero_le_one hε

include hε in
/-- **`𝒦f` has Gibbs mean zero.** -/
theorem transitK_mean {f : Ph → ℝ} (hf : HasTemperateGrowth f) : ∫ x,transitK 1 1 ε f x ∂G=0 := by
  have h := physical_quad_form (ν:=1) (g:=1) one_pos zero_le_one hε (HasTemperateGrowth.const (1:ℝ)) hf
  have d1 (s : Site n M) (x : Ph) : positionD s (fun _ : Ph => (1:ℝ)) x=0 := by simp [positionD]
  have d2 (s : Site n M) (x : Ph) : momentumD s (fun _ : Ph => (1:ℝ)) x=0 := by simp [momentumD]
  simp only [d1,d2,zero_mul,sub_zero,integral_zero,Finset.sum_const_zero,add_zero,one_mul] at h
  simp only [transitK]
  rw [integral_const_mul,show (fun x => generator 1 1 ε 0 f x)=fun x => -(-generator 1 1 ε 0 f x) by
    funext x; ring,integral_neg,h]; simp

/-- The sector coefficient of `C` in exact coordinates. -/
theorem sector_exact (C : sectorCoeff (n:=n) (M:=M) one_pos zero_le_one hε hs) :
    SectorSym (toExact ε (hartreeEnergyRoot n M one_pos zero_le_one hε hs) C.1) := by
  refine (exQuad_inSector hε (chart_conj_symm _ C.2.1)).mp ?_
  have := physicalO2_exact hε hs C.1
  unfold toExact at this
  rw [← this]; exact C.2.2

/-- **The degree-`≤2` part of `𝒦O_2C` lies in the sector space.** -/
theorem kP2_mem (C : sectorCoeff (n:=n) (M:=M) one_pos zero_le_one hε hs) :
    (PS 2).starProjection (v (physical_transitK_degree 1 1 ε
      (physical_O2_exact_grade one_pos zero_le_one hε hs C.1).1).temperate) ∈ Q2 := by
  haveI := gibbs_probability (n:=n) (M:=M) one_pos zero_le_one hε
  set Y' := toExact ε (hartreeEnergyRoot n M one_pos zero_le_one hε hs) C.1
  have hY' : SectorSym Y' := sector_exact hε hs C
  have fY : physicalO2 one_pos zero_le_one hε hs C.1=exQuad ε Y' := physicalO2_exact hε hs C.1
  set k := v (physical_transitK_degree 1 1 ε (physical_O2_exact_grade one_pos zero_le_one hε hs C.1).1).temperate
  set w := (PS 2).starProjection k
  have hk (u : H) (hu : u ∈ PS 2) : ⟪u,w⟫_ℝ=⟪u,k⟫_ℝ := by
    rw [← Submodule.inner_starProjection_left_eq_right,Submodule.starProjection_eq_self_iff.mpr hu]
  have hw : w ∈ gibbsNextGrade (n:=n) (M:=M) one_pos zero_le_one hε 0 := by
    refine ⟨Submodule.starProjection_apply_mem _ _,(Submodule.mem_orthogonal _ _).2 fun z hz => ?_⟩
    rw [hk z (gibbs_polynomial_space_nested (n:=n) (M:=M) one_pos zero_le_one hε 0 hz)]
    obtain ⟨⟨f0,hf0⟩,rfl⟩ := hz
    obtain ⟨c,hc⟩ := pol0_const (show Pol 0 f0 from hf0) rfl
    change ⟪v (show Pol 0 f0 from hf0).temperate,k⟫_ℝ=0
    rw [real_trial_inner]; simp only [hc]
    rw [integral_const_mul,transitK_mean hε (physicalO2_temperate one_pos zero_le_one hε hs _),mul_zero]
  obtain ⟨Yg,hYg,eYg⟩ := grade2_exTrial hε hw
  have hpair : ∀ Y : Matrix J J ℝ,Yᵀ=Y → qPair (ε:=ε) Y Yg=
      (n:ℝ)*(-2*frob Y (liouv (energyRoot n M ε) Y')+4*frob (faceProj Y) Y') := by
    intro Y hY
    have e1 : qPair (ε:=ε) Y Yg=⟪exTrial hε Y,exTrial hε Yg⟫_ℝ := by
      rw [exTrial,exTrial,real_trial_inner]; rfl
    rw [e1,eYg,hk _ (exTrial_grade2 hε Y).1,exTrial,real_trial_inner]
    simp only [transitK,fY]
    have e2 : (fun x => exQuad ε Y x*(-(n:ℝ)*generator 1 1 ε 0 (exQuad ε Y') x))=
        fun x => (n:ℝ)*(exQuad ε Y x*(-generator 1 1 ε 0 (exQuad ε Y') x)) := by funext x; ring
    rw [e2,integral_const_mul,exact_quad_form hε hY hY'.1,faceFrob_symm hY hY'.1]
  have hs' := grade2_sector hε hY' hYg hpair
  rw [← eYg]; exact exTrial_mem hε hs hs'

theorem pol2m {f : Ph → ℝ} (hf : Pol 2 f) {m : ℕ} (hm : 1 ≤ m) : Pol (2*m) f :=
  pad_same_parity hf (by omega) (by omega)

/-- **`D_F` in the paper's form.** For `F∈Q_2` (`Π_2F=F`), `F=O_2C` with `C` a sector coefficient and
`D_F=𝒦F-K_eF=-nεO_4𝖱_2C-b_0Π_{Q_2}O_2D_nC`. -/
theorem dF_eq (m : ℕ) (hm : 1 ≤ m) (F : PS (2*(m+1)))
    (hF : pi2V one_pos zero_le_one hε hs (m+1) (Nat.le_add_left 1 m) F=F) :
    ∃ C : sectorCoeff (n:=n) (M:=M) one_pos zero_le_one hε hs,
      (F : H)=o2Lin one_pos zero_le_one hε hs C.1 ∧
      ((kgV one_pos zero_le_one hε (m+1) F-keV one_pos zero_le_one hε hs (m+1) (Nat.le_add_left 1 m)
        (effectiveMatrix one_pos zero_le_one hε hs) F : PS (2*(m+1))) : H)=
      (-(n:ℝ)*ε) • physicalO4 one_pos zero_le_one hε hs
          (energyR2 (hartreeEnergyRoot n M one_pos zero_le_one hε hs)⁻¹ C.1)-
        ((n:ℝ)*ε^2) • (Q2).starProjection (o2Lin one_pos zero_le_one hε hs (dnLin one_pos zero_le_one hε hs C.1)) := by
  have hFQ : (F : H) ∈ Q2 := by
    have e : ((pi2V one_pos zero_le_one hε hs (m+1) (Nat.le_add_left 1 m) F : PS (2*(m+1))) : H)=
        (Q2).starProjection (F : H) := rfl
    rw [hF] at e; rw [e]; exact Submodule.starProjection_apply_mem _ _
  obtain ⟨C,hC⟩ := LinearMap.mem_range.mp hFQ
  refine ⟨C,hC.symm,?_⟩
  have hp2 := (physical_O2_exact_grade one_pos zero_le_one hε hs C.1).1
  set f := physicalO2 one_pos zero_le_one hε hs C.1
  have hfm : Pol (2*m) f := pol2m hp2 hm
  have eF : F=⟨v hfm.temperate,polySpace_mono one_pos zero_le_one hε (Nat.le_succ m)
      (real_trial_mem one_pos zero_le_one hε hfm)⟩ := Subtype.ext hC.symm
  set k := v (physical_transitK_degree 1 1 ε hp2).temperate
  -- `𝒦F`
  have eK : (kgV one_pos zero_le_one hε (m+1) F : H)=k := by
    rw [eF,kgV_low one_pos zero_le_one hε m hfm]
  -- `K_eF`
  have eQ : (Q2).orthogonalProjection (F : H)=o2Equiv one_pos zero_le_one hε hs C := by
    rw [Submodule.orthogonalProjection_mem_subspace_eq_self (K:=Q2) ⟨_,hFQ⟩]
    apply Subtype.ext; simp only [o2Equiv]; exact hC.symm
  have eE : effectiveMatrix one_pos zero_le_one hε hs (o2Equiv one_pos zero_le_one hε hs C)=
      (Q2).orthogonalProjection (kO2Lin one_pos zero_le_one hε hs C.1+
        ((n:ℝ)*ε^2) • o2Lin one_pos zero_le_one hε hs (dnLin one_pos zero_le_one hε hs C.1)) := by
    simp only [effectiveMatrix,LinearMap.coe_toContinuousLinearMap',LinearMap.coe_comp,Function.comp_apply,
      LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,Submodule.coe_subtype,LinearMap.add_apply,
      LinearMap.smul_apply,ContinuousLinearMap.coe_coe]
  have ek : kO2Lin one_pos zero_le_one hε hs C.1=k :=
    real_trial_congr one_pos zero_le_one hε (transitK_O2_temperate one_pos zero_le_one hε hs C.1)
      (physical_transitK_degree 1 1 ε hp2).temperate rfl
  have eKE : (keV one_pos zero_le_one hε hs (m+1) (Nat.le_add_left 1 m) (effectiveMatrix one_pos zero_le_one hε hs) F : H)=
      (Q2).starProjection k+((n:ℝ)*ε^2) • (Q2).starProjection
        (o2Lin one_pos zero_le_one hε hs (dnLin one_pos zero_le_one hε hs C.1)) := by
    change ((effectiveMatrix one_pos zero_le_one hε hs ((Q2).orthogonalProjection (F : H)) : Q2) : H)=_
    rw [eQ,eE,ek,map_add,map_smul,Submodule.coe_add,Submodule.coe_smul]; rfl
  -- the degree-`≤2` part of `𝒦F` is its sector part
  have ePQ : (Q2).starProjection k=(PS 2).starProjection k := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (kP2_mem hε hs C) fun u hu => ?_
    exact Submodule.inner_left_of_mem_orthogonal
      (quadSpace_le one_pos zero_le_one hε hs 1 le_rfl hu) (Submodule.sub_starProjection_mem_orthogonal k)
  have hp4 : Pol (2+2) (transitK 1 1 ε f) := physical_transitK_degree 1 1 ε hp2
  have eG : gibbsGradeProjection one_pos zero_le_one hε 2 k=k-(PS 2).starProjection k :=
    gibbs_project_next_grade one_pos zero_le_one hε hp4
  have eA := physical_energy_quadratic_ascent one_pos zero_le_one hε hs C.1 (fun a b => by
    have := congrFun (congrFun C.2.1 b) a; simpa [transpose_apply] using this)
  simp only at eA
  have eA' : gibbsGradeProjection one_pos zero_le_one hε 2 k=(-(n:ℝ)*ε) • physicalO4 one_pos zero_le_one hε hs
      (energyR2 (hartreeEnergyRoot n M one_pos zero_le_one hε hs)⁻¹ C.1) := eA
  rw [Submodule.coe_sub,eK,eKE,ePQ,← eA',eG]
  abel

end
end SlabHeat3D
