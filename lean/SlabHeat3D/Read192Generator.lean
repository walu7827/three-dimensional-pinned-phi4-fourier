import SlabHeat3D.Read192Product
namespace SlabHeat3D.EulerSum
open Finset Set Matrix Filter NormedSpace
open scoped Matrix Topology Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "Mat" => Matrix S S ℝ
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)

omit [NeZero M] in
private theorem drift_near192 {B : Mat} {r : ℕ} (h : range192 r B) :
    near192 site192 site192 r (energyDriftMatrix B) := by
  intro i j far
  cases i <;> cases j
  · rfl
  · exact h _ _ far
  · exact neg_eq_zero.mpr (h _ _ far)
  · rename_i i j
    have ne : i≠j := by rintro rfl; simp [site192,slab_steps_self] at far
    simp [energyDriftMatrix,diagonal_apply_ne _ ne]

private theorem drift_error192 (A B : Mat) {δ : ℝ} (hd : 0≤δ) (e : ‖A-B‖≤δ) :
    ‖energyDriftMatrix A-energyDriftMatrix B‖≤δ := by
  apply op192 hd
  intro v
  let x := fun i => v (Sum.inl i)
  let y := fun i => v (Sum.inr i)
  have h := array192 e
  have u := h x
  have w := h y
  change (∑ i,(((energyDriftMatrix A-energyDriftMatrix B) *ᵥ v) i)^2)≤_
  rw [sub_mulVec,energy_drift_matrix_action,energy_drift_matrix_action,
    Fintype.sum_sum_type,Fintype.sum_sum_type,mul_add]
  change (∑ i,((A *ᵥ y) i-(B *ᵥ y) i)^2)+
    (∑ i,(-(A *ᵥ x) i-friction i*y i-(-(B *ᵥ x) i-friction i*y i))^2)≤_
  have eq (i : S) : (-(A *ᵥ x) i-friction i*y i-(-(B *ᵥ x) i-friction i*y i))^2=
      ((A *ᵥ x) i-(B *ᵥ x) i)^2 := by ring
  simp_rw [eq]
  change (∑ i,(((A-B) *ᵥ x) i)^2)≤_ at u
  change (∑ i,(((A-B) *ᵥ y) i)^2)≤_ at w
  rw [sub_mulVec] at u w
  rw [add_comm]
  exact add_le_add u w

/-- The face friction is retained exactly, including coincident faces. -/
theorem generator192 (t : ℝ) {δ : ℝ} (hd : 0<δ) :
    ∃ r : ℕ,∀ (n M : ℕ) [NeZero M] {ε : ℝ} (a : 0≤ε) (s : 3*ε<ν^4),
      let B := hartreeEnergyRoot n M p zero_le_one a s
      ∃ G : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ,
        near192 site192 site192 r G ∧ ‖t • (energyDriftMatrix B)ᵀ-G‖≤δ := by
  have tp : 0<‖t‖+1 := by positivity
  obtain ⟨P,_,b⟩ := roots192 p (div_pos hd tp)
  refine ⟨P.natDegree,?_⟩
  intro n M _ ε a s
  let D := Polynomial.aeval (physicalHartree n M p zero_le_one a s) P
  have hb := b n M a s
  dsimp only at hb ⊢
  obtain ⟨h,_,e,_⟩ := hb
  refine ⟨t • (energyDriftMatrix D)ᵀ,?_,?_⟩
  · intro i j far
    rw [Matrix.smul_apply,near_transpose192 (drift_near192 h) i j far,smul_zero]
  · rw [←smul_sub,norm_smul,←Matrix.transpose_sub,transpose_norm192]
    refine (mul_le_mul_of_nonneg_left (drift_error192 _ _ (div_pos hd tp).le e)
      (norm_nonneg _)).trans ?_
    rw [←mul_div_assoc,div_le_iff₀ tp]
    nlinarith only [hd]

end
end SlabHeat3D.EulerSum
