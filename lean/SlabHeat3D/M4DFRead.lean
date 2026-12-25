import SlabHeat3D.M4TrialPair
import SlabHeat3D.M4DnSector
import SlabHeat3D.M4FirstSrc

/-!
# M4: the input `D_F` read by an arbitrary test

technical.tex, end of the proof of (weak): "On the left the first source and the full quadratic
descent give `-⟨x,D_F⟩∫χ`, since `D_F=-nεO_4𝖱_2O_2^{-1}F-b_0O_2D_nO_2^{-1}F`." The paper's `O_4`
and `O_2` (`physicalO4`, `o2Lin`) are the slot observables of the flattened `𝖱_2C` and of the
matrix (`o4_slot`, `o2_slot`), so `⟨x,D_F⟩` is read by the test coefficients `x_2,x_4` through the
true Gram operators at degrees two and four (`dF_read`).
-/

namespace SlabHeat3D
open Finset MeasureTheory FiniteMin Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped InnerProductSpace

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "Pol" => ParityPolynomial (Phase n M)

section obs
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg hε hs
local notation "v" => realTrial hν hg hε
local notation "O" => slotObservable hν hg hε
local notation "G" => gibbs n M ν g ε

/-- The quartic energy evaluation is the slot evaluation of the flattened tensor. -/
theorem quartic_slots (W : Matrix I I ℝ) (F : FourSlots J → ℝ) (x : Ph) :
    energyQuartic W F x=energySlots W (fun t => F (flat t)) x := by
  unfold energyQuartic fourEvaluation energySlots slotEval slotPair slotWeight
  rw [← flat.sum_comp]
  refine sum_congr rfl fun t _ => ?_
  simp [fourWeight,Fin.prod_univ_four,flat,mul_assoc]

/-- **The paper's `O_4` is the slot observable of the flattened tensor.** -/
theorem o4_slot (F : FourSlots J → ℝ) :
    physicalO4 hν hg hε hs F=(O U (fun t => F (flat t))).val := by
  unfold physicalO4 slotObservable
  simp only
  congr 1
  exact real_trial_congr hν hg hε (energy_quartic_poly _ F).temperate _ (funext fun x => quartic_slots _ F x)

/-- The two-slot energy evaluation is the energy quadratic. -/
theorem slots_matSlot (W : Matrix I I ℝ) (C : Matrix J J ℝ) (x : Ph) :
    energySlots W (matSlot C) x=energyQuadratic W C x := by
  rw [energySlots_two]; rfl

/-- **The paper's `O_2` is the slot observable of the matrix**: projecting the energy quadratic
onto the degree-two grade removes exactly its mean. -/
theorem o2_slot (C : Matrix J J ℝ) :
    realTrial hν hg hε (physicalO2_temperate hν hg hε hs C)=(O U (matSlot C)).val := by
  haveI := gibbs_probability (n:=n) (M:=M) hν hg hε
  set q := energyQuadratic U C
  have hq : Pol 2 q := energy_quadratic_poly U C
  set c := ∫ z,q z ∂G
  have hcen : Pol 2 (physicalO2 hν hg hε hs C) := centered_energy_quadratic_poly ν g ε _ C
  have mean0 : ∫ x,physicalO2 hν hg hε hs C x ∂G=0 := by
    have hi := (physical_temperate_integrable (ν:=ν) (g:=g) (ε:=ε) hν hg hε hq.temperate).1
    simp only [physicalO2,centeredEnergyQuadratic]
    rw [integral_sub hi (integrable_const _),integral_const]; simp [q]
  have mem : v hcen.temperate ∈ gibbsNextGrade (n:=n) (M:=M) hν hg hε 0 := by
    refine ⟨real_trial_mem hν hg hε hcen,?_⟩
    refine (real_trial_orthogonal hν hg hε _).2 fun b hb => ?_
    obtain ⟨c',hc'⟩ := pol0_const hb rfl
    simp only [hc']
    rw [integral_const_mul,mean0,mul_zero]
  have hk : Pol 0 (fun _ : Ph => c) := ParityPolynomial.const c
  have split : v (energy_slots_degree U (matSlot C)).temperate=v hcen.temperate+v hk.temperate := by
    rw [← real_trial_add']
    apply real_trial_congr
    funext x
    simp only [Pi.add_apply,slots_matSlot,physicalO2,centeredEnergyQuadratic]
    ring
  unfold slotObservable
  symm
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero mem fun w hw => ?_
  rw [split,add_sub_cancel_left]
  have h1 : v hk.temperate ∈ gibbsPolynomialSpace (n:=n) (M:=M) hν hg hε 0 := real_trial_mem hν hg hε hk
  rw [real_inner_comm]
  exact (Submodule.mem_orthogonal' _ _).1 hw.2 _ h1

end obs

section read
variable {ε : ℝ} (hε : 0≤ε) (hs : 3*ε<(1:ℝ)^4)
local notation "U" => hartreeEnergyRoot n M one_pos zero_le_one hε hs
local notation "H" => Lp ℝ 2 (gibbs n M 1 1 ε)
local notation "PS" => gibbsPolynomialSpace (n:=n) (M:=M) one_pos zero_le_one hε
local notation "GR" => grV (n:=n) (M:=M) one_pos zero_le_one hε
local notation "O" => slotObservable one_pos zero_le_one hε

/-- A grade of degree `2k+2≤2(m+1)` as an element of the test space. -/
def gradePS (m k : ℕ) (hk : k ≤ m) (a : SlotArray J (2*k+2)) : PS (2*(m+1)) :=
  ⟨(O (U) a).val,polySpace_mono one_pos zero_le_one hε (by omega : k+1 ≤ m+1) (O (U) a).property.1⟩

/-- **`D_F` read by an arbitrary test**:
`⟨x,D_F⟩=-nε4!⟨x_4,E_4𝖱_2C⟩-b_02!⟨x_2,E_2D_nC⟩` with the true Gram operators. -/
theorem dF_read (m : ℕ) (hm : 1 ≤ m) {r0 r1 : ℝ}
    {O0 : symmetricTensors J (2*0+1+1) →ₗ[ℂ] (Ph → ℂ)} {E0 Q0}
    (hD0 : DiagonalGradeEstimate (U) 1 1 ε r0 O0 E0 Q0)
    {O1 : symmetricTensors J (2*1+1+1) →ₗ[ℂ] (Ph → ℂ)} {E1 Q1}
    (hD1 : DiagonalGradeEstimate (U) 1 1 ε r1 O1 E1 Q1)
    (C : Matrix J J ℝ) (x : PS (2*(m+1))) (h : ∀ k,SlotArray J (2*k+2)) (hh : ∀ k,SlotSymmetric (h k))
    (eh : ∀ k (hk : k ≤ m),(O (U) (h k)).val=((GR m ⟨k+1,by omega⟩ x : PS (2*(m+1))) : H)) :
    ⟪(x : H),(-(n:ℝ)*ε) • physicalO4 one_pos zero_le_one hε hs (energyR2 (U)⁻¹ C)-
        ((n:ℝ)*ε^2) • o2Lin one_pos zero_le_one hε hs (dnLin one_pos zero_le_one hε hs C)⟫_ℝ=
      -(n:ℝ)*ε*(((2*1+2).factorial:ℝ)*∑ t,h 1 t*((E1 (symC (fun t : Fin (2*1+2) → J => energyR2 (U)⁻¹ C (flat t))
        (r2_sym _ C))).val t).re)-
      (n:ℝ)*ε^2*(((2*0+2).factorial:ℝ)*∑ t,h 0 t*((E0 (symC (matSlot (dnLin one_pos zero_le_one hε hs C))
        (matSlot_symm (physical_fourth_return_symmetric one_pos zero_le_one hε hs C)))).val t).re) := by
  have p4 := pair_gram_k one_pos zero_le_one hε m 1 hm hD1 (r2_sym (U)⁻¹ C)
    (gradePS hε hs m 1 hm (fun t => energyR2 (U)⁻¹ C (flat t))) rfl x (hh 1) (eh 1 hm)
  have p2 := pair_gram_k one_pos zero_le_one hε m 0 (by omega) hD0
    (matSlot_symm (physical_fourth_return_symmetric one_pos zero_le_one hε hs C))
    (gradePS hε hs m 0 (by omega) (matSlot (dnLin one_pos zero_le_one hε hs C))) rfl x (hh 0) (eh 0 (by omega))
  have q4 : ⟪(x : H),(O (U) (fun t => energyR2 (U)⁻¹ C (flat t))).val⟫_ℝ=
      ((2*1+2).factorial:ℝ)*∑ t,h 1 t*((E1 (symC (fun t : Fin (2*1+2) → J => energyR2 (U)⁻¹ C (flat t))
        (r2_sym _ C))).val t).re := p4
  have q2 : ⟪(x : H),(O (U) (matSlot (dnLin one_pos zero_le_one hε hs C))).val⟫_ℝ=
      ((2*0+2).factorial:ℝ)*∑ t,h 0 t*((E0 (symC (matSlot (dnLin one_pos zero_le_one hε hs C))
        (matSlot_symm (physical_fourth_return_symmetric one_pos zero_le_one hε hs C)))).val t).re := p2
  rw [inner_sub_right,inner_smul_right,inner_smul_right,o4_slot]
  unfold o2Lin
  simp only [LinearMap.coe_mk,AddHom.coe_mk]
  rw [o2_slot,q4,q2]

end read

end
end SlabHeat3D
