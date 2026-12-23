import SlabHeat3D.M4GrShiftLayer
import SlabHeat3D.M4RetEps

/-!
# M4, le:gr-loc: the inverse roots differ only at the faces

The position rows of `T_ret` are rows of `U^{-1}`. As for `U` itself (`face_root_decay`),
`|(U₀^{-1}-K_per^{-1/2})(x,y)|≤L e^{-s(d(x)+d(y)+|x_⊥-y_⊥|)}`: `x^{-1/2}` is analytic
on the common spectral interval and `K₀-K_per` lives on the closing bonds.
-/

namespace SlabHeat3D.EulerSum
open Finset Set Matrix
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
noncomputable section

theorem free_inv_cfc {ν : ℝ} (hν : 0<ν) (n M : ℕ) [NeZero M] :
    (freeRoot n M hν)⁻¹=cfc (fun x => (Real.sqrt x)⁻¹) (physicalHartree n M hν zero_le_one le_rfl (zero_stiff hν)) := by
  have hK := physical_Hartree_posDef (n:=n) (M:=M) hν zero_le_one le_rfl (zero_stiff hν)
  have h := hK.isHermitian.isSelfAdjoint
  have e1 : freeRoot n M hν=cfc Real.sqrt (physicalHartree n M hν zero_le_one le_rfl (zero_stiff hν)) := by
    unfold freeRoot hartreeEnergyRoot
    rw [CFC.sqrt_eq_real_sqrt _ hK.posSemidef.nonneg,cfcₙ_eq_cfc (hf0:=Real.sqrt_zero)]
  have nz : ∀ x ∈ spectrum ℝ (physicalHartree n M hν zero_le_one le_rfl (zero_stiff hν)),Real.sqrt x≠0 :=
    fun x hx => (Real.sqrt_pos_of_pos ((sq_pos_of_pos hν).trans_le
      ((spectrum192 hν le_rfl (zero_stiff hν)) hx).1)).ne'
  rw [Matrix.nonsing_inv_eq_ringInverse,e1,cfc_inv Real.sqrt _ nz Real.continuous_sqrt.continuousOn h]

/-- **The inverse roots differ only at the faces.** -/
theorem face_inv_decay {ν : ℝ} (hν : 0<ν) :
    ∃ q ∈ Ioo (0:ℝ) 1,∃ L>0,∀ (n M : ℕ) [NeZero M] (x y : Site n M),
      |((freeRoot n M hν)⁻¹-(bareRoot ν n M)⁻¹) x y| ≤ L*q^(faceDist x y/2) := by
  have hv : ν^2+12 ≤ forwardCost ν 1^2 := by
    unfold forwardCost; nlinarith [sq_nonneg ν]
  have hu : 0<ν^2 := sq_pos_of_pos hν
  obtain ⟨q,hq,L,lp,h⟩ := cfc_diff_entry hu (sq_nonneg (forwardCost ν 1)) (-1/2)
    (fun x => (Real.sqrt x)⁻¹)
    (ContinuousOn.inv₀ Real.continuous_sqrt.continuousOn fun x hx => (Real.sqrt_pos_of_pos (hu.trans_le hx.1)).ne')
    (fun x hx => by
      show (Real.sqrt x)⁻¹=x^(-1/2:ℝ)
      rw [Real.sqrt_eq_rpow,← Real.rpow_neg hx.le]; norm_num)
  refine ⟨q,hq,2*L,by positivity,?_⟩
  intro n M _ x y
  have hK := physical_Hartree_posDef (n:=n) (M:=M) hν zero_le_one le_rfl (zero_stiff hν)
  have hP := bare_periodic_positive (n:=n) (M:=M) hν
  rw [free_inv_cfc hν,bare_inv_cfc hν]
  refine h (Site n M) slabSteps torusSteps slab_steps_self slab_steps_triangle torusSteps_self torusSteps_tri
    _ _ hK.isHermitian.isSelfAdjoint hP.isHermitian.isSelfAdjoint
    (fun i j far => stiffness_bond_support i j far) (bare_periodic_support ν)
    (spectrum192 hν le_rfl (zero_stiff hν))
    ((bare_periodic_spectrum hν).trans (Icc_subset_Icc le_rfl hv)) x y _ ?_
  intro u v huv
  rw [free_minus_periodic hν,neg_apply,neg_ne_zero] at huv
  obtain ⟨a,hu,hw⟩ := closing_entry_ne huv
  have huv2 : u.2=v.2 := by
    rcases hu with rfl|rfl <;> rcases hw with rfl|rfl <;> rfl
  have s1 := slab_steps_face (x:=x) hu
  have s2 := torus_steps_face (y:=y) hw
  have s3 := trd_split (x:=x) (y:=y) huv2
  unfold faceDist
  omega

theorem face_inv_exp {ν : ℝ} (hν : 0<ν) :
    ∃ s>0,∃ L>0,∀ (n M : ℕ) [NeZero M] (x y : Site n M),
      |((freeRoot n M hν)⁻¹-(bareRoot ν n M)⁻¹) x y| ≤ L*Real.exp (-s*faceDist x y) := by
  obtain ⟨q,hq,L,lp,h⟩ := face_inv_decay hν
  have lq := Real.log_neg hq.1 hq.2
  refine ⟨-Real.log q/2,by linarith,L*Real.exp (-Real.log q/2),by positivity,?_⟩
  intro n M _ x y
  refine (h n M x y).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ lp.le
  rw [← Real.exp_add,← Real.rpow_natCast,Real.rpow_def_of_pos hq.1,Real.exp_le_exp]
  have hk : (faceDist x y:ℝ) ≤ 2*((faceDist x y/2 : ℕ):ℝ)+1 := by
    have e : faceDist x y ≤ 2*(faceDist x y/2)+1 := by omega
    exact_mod_cast e
  nlinarith

end

end SlabHeat3D.EulerSum
