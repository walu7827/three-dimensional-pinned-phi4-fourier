import SlabHeat3D.Return197Bound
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
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "J" => SlabCoord S

variable {k : ℕ}
local notation "A" => fun (B : Mat) => energyPositionRow B⁻¹

private theorem insert_mass198 (T : S → ComplexSlots J k) :
    cMass (∑ i,attachThree (A U i) (T i))≤(readingScale ν^3)^2*∑ i,cMass (T i) := by
  let Y := fun i => attachLeg (A U i) (attachLeg (A U i) (T i))
  have eq : (∑ i,attachThree (A U i) (T i))=send197 U false (fun v i => Y i v) := by
    funext v
    simp only [Finset.sum_apply,send197,position_site_row]
    rfl
  rw [eq]
  apply (send_mass197 p a s false _).trans
  rw [sum_comm,show (readingScale ν^3)^2=readingScale ν^2*(readingScale ν^2*readingScale ν^2)
    by ring,mul_assoc (readingScale ν^2) (readingScale ν^2*readingScale ν^2)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [mul_sum]
  apply sum_le_sum; intro i _
  have h : legMass (A U i)≤readingScale ν^2 := by
    rw [reading_scale_sq]
    exact (physical_position_length p zero_le_one a s i).trans (by linarith)
  change cMass (attachLeg _ (attachLeg _ (T i)))≤_
  rw [attached_mass,attached_mass,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul h h (leg_mass_nonneg _) (sq_nonneg _)) (c_mass_nonneg _)

/-- At birth two old labels commute past all three insertions.
The momentum slice is a restriction of the previous free labels. -/
theorem old_birth198 (sh : Fin 2 → Equiv.Perm S) (e : MarkLayout (k+3) (k+1))
    (old : ¬touchesNew e) (c : Fin 2 → Bool) (X : ComplexSlots J (k+1)) :
    ∃ g : MarkLayout (k+1) (k-2+1),
      size193 sh U 0 e c (rawRise U⁻¹ X)≤readingScale ν^3*size193 sh U 0 g c X := by
  obtain ⟨f,hf⟩ := match_old_layout e old
  refine ⟨skipMark f,?_⟩
  unfold size193
  rw [same_marks_length193 sh U 0 _ e _ hf,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply (sq_le_sq₀ (coeff_nonneg _) (mul_nonneg (pow_nonneg (reading_scale_pos ν).le _) (coeff_nonneg _))).mp
  rw [c_length_sq,mul_pow,c_length_sq]
  have h := inherited_mass193 p zero_le_one a s sh (t:=0) le_rfl 0 f c X
  rw [zero_add,sum_comm] at h
  apply le_trans _ (mul_le_mul_of_nonneg_left h (sq_nonneg _))
  rw [cMass,Fintype.sum_prod_type,sum_comm,mul_sum]
  apply sum_le_sum; intro j _
  have eq := inherited_read_identity193 sh U 0 0 f c X j
  have z (x : J → ℝ) : oneCoefficientFlow U 0 x=x := by simp [oneCoefficientFlow]
  simp only [propagate_zero,z] at eq
  exact (congrArg cMass eq).le.trans (insert_mass198 p a s (fun i => inheritedTail193 sh U 0 0 f c X i j))

end
end SlabHeat3D.EulerSum
