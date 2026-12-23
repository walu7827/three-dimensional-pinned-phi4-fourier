import SlabHeat3D.M4GrShiftProp
import SlabHeat3D.HartreeLayers
import SlabHeat3D.M4GrP
import SlabHeat3D.M4Insertions
import SlabHeat3D.M4GrVSlab

/-!
# M4: `𝒫_j` commutes with `𝖢_j` (growing.tex, after (gr-P))

growing.tex:
> Transverse translations commute with the open-slab drift, so `𝒫_j` commutes
> exactly with `𝖢_j`.

`drift_shift_inv`: the drift `C^T` of the Hartree root is invariant under the
transverse translations (the Hartree profile is, `physical_hartree_transverse_translation`;
the root by uniqueness of the square root); hence `tShift_comm`. `oneLeg_comm`:
`U(t)=e^{tC^T}` commutes with `C^T`. `grP_comm`: `𝒫_j𝖢_j=𝖢_j𝒫_j`.
-/

namespace SlabHeat3D
open Finset Matrix Tensor FiniteMin
open scoped MatrixOrder
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M] {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "I" => Site n M
local notation "J" => SlabCoord I

theorem root_shift_inv (k : Face M) (i j : I) :
    hartreeEnergyRoot n M hν zero_le_one hε hs (transverseTranslate k i) (transverseTranslate k j)=
      hartreeEnergyRoot n M hν zero_le_one hε hs i j := by
  let e := transverseTranslate (n:=n) k
  have h : hartreeEnergyRoot n M hν zero_le_one hε hs=(hartreeEnergyRoot n M hν zero_le_one hε hs).submatrix e e := by
    apply CFC.sqrt_unique _ (((physical_energy_root_posDef hν zero_le_one hε hs).posSemidef.submatrix e).nonneg)
    rw [Matrix.submatrix_mul_equiv,physical_energy_root_square]
    unfold physicalHartree
    rw [← hartree_matrix_translate]
    exact congrArg (hartreeMatrix ν 1 ε) (funext (physical_hartree_transverse_translation hν zero_le_one hε hs k))
  exact congrArg (fun L => L i j) h.symm

theorem shiftCoord_eq (z : ℤ × ℤ) (b : J) :
    shiftCoord (n:=n) (M:=M) z b=Sum.map (transverseTranslate ((z.1:ZMod M),(z.2:ZMod M)))
      (transverseTranslate ((z.1:ZMod M),(z.2:ZMod M))) b := by
  rcases b with x|x <;> rfl

theorem drift_shift_inv (z : ℤ × ℤ) (b c : J) :
    (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ (shiftCoord z b) (shiftCoord z c)=
      (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ b c := by
  have d (u v : I) (k : Face M) : (diagonal (fun i => -friction i)) (transverseTranslate k u) (transverseTranslate k v)=
      (diagonal (fun i => -friction i)) u v := by
    simp only [diagonal_apply,Equiv.apply_eq_iff_eq]
    rfl
  rw [shiftCoord_eq,shiftCoord_eq]
  rcases b with x|x <;> rcases c with y|y <;>
    simp [energyDriftMatrix,root_shift_inv hν hε hs,d]

theorem tShift_comm (z : ℤ × ℤ) :
    Commute (tShift (n:=n) (M:=M) z) (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ := by
  set C := (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ
  let e := shiftEquiv (n:=n) (M:=M) z
  change tShift z*C=C*tShift z
  ext b c
  rw [Matrix.mul_apply,Matrix.mul_apply]
  simp only [tShift,ite_mul,one_mul,zero_mul,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,if_true]
  have : ∀ s,(c=shiftCoord z s)=(s=e.symm c) := fun s => by
    apply propext; constructor
    · rintro rfl; exact (e.symm_apply_apply s).symm
    · rintro rfl; exact (e.apply_symm_apply c).symm
  simp only [this,sum_ite_eq',mem_univ,if_true]
  have h := drift_shift_inv hν hε hs z b (e.symm c)
  have e2 : shiftCoord z (e.symm c)=c := e.apply_symm_apply c
  rw [e2] at h; exact h

theorem oneLeg_mv (U : Matrix I I ℝ) (t : ℝ) (v : J → ℝ) :
    oneLegMat U t *ᵥ v=mflow (energyDriftMatrix U)ᵀ t v := (mflow_mulVec _ _ _).symm

theorem oneLeg_comm (U : Matrix I I ℝ) (t : ℝ) :
    Commute (oneLegMat U t) (energyDriftMatrix U)ᵀ := by
  set C := (energyDriftMatrix U)ᵀ
  have hc : Commute (NormedSpace.exp (t • C.mulVecLin.toContinuousLinearMap)) C.mulVecLin.toContinuousLinearMap :=
    ((Commute.refl _).smul_left t).exp_left
  change oneLegMat U t*C=C*oneLegMat U t
  refine ext_of_mulVec_single fun c => ?_
  rw [← mulVec_mulVec,← mulVec_mulVec,oneLeg_mv,oneLeg_mv]
  have := congrArg (fun L : (J → ℝ) →L[ℝ] (J → ℝ) => L (Pi.single c 1)) hc.eq
  exact this

theorem termMat_comm (U : Matrix I I ℝ) (hU : ∀ z : ℤ × ℤ,Commute (tShift (n:=n) (M:=M) z) (energyDriftMatrix U)ᵀ)
    (H τ : ℝ) (z : ℤ × ℤ) {j : ℕ} (i l : Fin j) :
    Commute (termMat U H τ z i l) (energyDriftMatrix U)ᵀ := by
  unfold termMat
  split_ifs
  · exact (hU z).mul_left (oneLeg_comm U _)
  · exact oneLeg_comm U _

theorem leg_comm_of (A B : Matrix J J ℝ) (h : Commute A B) {j : ℕ} (l k : Fin j) :
    Commute (legOp A l) (legOp B k) := by
  by_cases e : l=k
  · subst e
    change (legOp A l).comp (legOp B l)=(legOp B l).comp (legOp A l)
    rw [legOp_mul,legOp_mul,h.eq]
  · exact legOp_comm A B e

/-- **`𝒫_j` commutes with `𝖢_j`** (growing.tex after (gr-P)), for any `U` whose drift
commutes with the transverse translations. -/
theorem grP_comm_of (U : Matrix I I ℝ) (hU : ∀ z : ℤ × ℤ,Commute (tShift (n:=n) (M:=M) z) (energyDriftMatrix U)ᵀ)
    (H : ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ) (j : ℕ) :
    Commute (grP U H a τ z j) (cSum (energyDriftMatrix U)ᵀ) := by
  unfold grP cSum
  refine Commute.sum_left _ _ _ fun i _ => Commute.sum_left _ _ _ fun ν' _ => ?_
  have h : Commute (termOp U H (τ ν') (z ν') i) (∑ k,legOp (energyDriftMatrix U)ᵀ k) := by
    refine Commute.sum_right _ _ _ fun k _ => ?_
    unfold termOp
    refine Commute.list_prod_left _ _ fun x hx => ?_
    obtain ⟨l,-,rfl⟩ := List.mem_map.mp hx
    exact leg_comm_of _ _ (termMat_comm U hU H _ _ i l) l k
  change (a ν' • termOp U H (τ ν') (z ν') i)*_=_*(a ν' • termOp U H (τ ν') (z ν') i)
  refine ContinuousLinearMap.ext fun W => ?_
  have hW := congrArg (fun L : Ten J j →L[ℝ] Ten J j => L W) h.eq
  simp only [ContinuousLinearMap.mul_apply] at hW
  simp only [ContinuousLinearMap.mul_apply,ContinuousLinearMap.smul_apply,map_smul,hW]

theorem grP_comm (H : ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ) (j : ℕ) :
    Commute (grP (hartreeEnergyRoot n M hν zero_le_one hε hs) H a τ z j)
      (cSum (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ) :=
  grP_comm_of _ (tShift_comm hν hε hs) H a τ z j

/-- The level generator `A=n𝖢_j-s`. -/
def levGen (j : ℕ) (nn s : ℝ) : Ten J j →L[ℝ] Ten J j :=
  nn • cSum (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ-s • 1

/-- **The explicit formula of le:gr-coarse on the slab**: within an interval at one
level (no rise), with `A=n𝖢_j-s` and the insertion `b_0𝒫_j`, `l` insertions give exactly
`((b_0t)^l/l!)e^{tA}𝒫_j^lY_0(0)`; it holds because `𝒫_j` commutes with `𝖢_j`. -/
theorem gr_coarse_formula (H : ℝ) {ι : Type*} [Fintype ι] (a τ : ι → ℝ) (z : ι → ℤ × ℤ) (j : ℕ)
    (nn s b0 : ℝ) (Y : ℕ → ℝ → Ten J j)
    (hY0 : ∀ t,HasDerivAt (Y 0) (levGen hν hε hs j nn s (Y 0 t)) t)
    (hY : ∀ l t,HasDerivAt (Y (l+1)) (levGen hν hε hs j nn s (Y (l+1) t)+
      b0 • grP (hartreeEnergyRoot n M hν zero_le_one hε hs) H a τ z j (Y l t)) t)
    (hinit : ∀ l,Y (l+1) 0=0) (l : ℕ) (t : ℝ) :
    Y l t=((b0*t)^l/l.factorial) • NormedSpace.exp (t • levGen hν hε hs j nn s)
      (((grP (hartreeEnergyRoot n M hν zero_le_one hε hs) H a τ z j)^l) (Y 0 0)) := by
  have hc := grP_comm (n:=n) (M:=M) hν hε hs H a τ z j
  have hAP : Commute (levGen hν hε hs j nn s)
      (grP (hartreeEnergyRoot n M hν zero_le_one hε hs) H a τ z j) := by
    refine ContinuousLinearMap.ext fun W => ?_
    have hW := congrArg (fun L : Ten J j →L[ℝ] Ten J j => L W) hc.eq
    simp only [ContinuousLinearMap.mul_apply] at hW
    simp only [levGen,ContinuousLinearMap.mul_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply,map_sub,map_smul,hW]
  exact FiniteMin.insertion_formula _ _ hAP b0 Y hY0 hY hinit l t

/-- **Dissipation of the level generator**: `⟨v,(n𝖢_j-s)v⟩≤-s‖v‖²` (`n>0`, `nn≥0`). -/
theorem levGen_dis (hn : 0<n) (j : ℕ) {nn : ℝ} (hnn : 0 ≤ nn) (s : ℝ) (v : Ten J j) :
    inner ℝ v (levGen hν hε hs j nn s v) ≤ -s*‖v‖^2 := by
  have h := slab_gr_layer_first hν zero_le_one hε hs hn v
  have h0 : 0 ≤ ∑ l,‖Tensor.legOp (Matrix.diagonal (Sum.elim (fun _ : I => (0:ℝ)) friction)) l v‖^2 :=
    sum_nonneg fun l _ => sq_nonneg _
  have hc : inner ℝ v (cSum (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ v) ≤ 0 := by
    rw [real_inner_comm]; linarith
  simp only [levGen,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,
    inner_sub_right,inner_smul_right,real_inner_self_eq_norm_sq]
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hnn hc]

end

end SlabHeat3D
