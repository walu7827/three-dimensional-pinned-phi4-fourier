import SlabHeat3D.ProjectedGramPair
import SlabHeat3D.DiagonalDriftSecondLine
import SlabHeat3D.Multi194Result
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Filter
open scoped Matrix Topology ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {n M L : ℕ} [NeZero M] {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "Z" => symmetricDegrees (SlabCoord (Site n M)) L
local notation "G" => actualDegreeGram (n:=n) (M:=M) (L:=L) p zero_le_one a s
local notation "P" => projectedGram p zero_le_one a s
local notation "S" => symmetricTensors (SlabCoord (Site n M)) (L+1)

/-- The matrix acting in (175) is fixed by the physical pairings in
(173), independently of the choice of a lower inverse. -/
theorem diagonal_identify194 (T : Z →ₗ[ℂ] Z) (right : ∀ x,G (T x)=x)
    {r : ℝ} {o : S →ₗ[ℂ] (Phase n M → ℂ)} {E : S ≃ₗ[ℂ] S} {q : S →ₗ[ℂ] S}
    (diag : DiagonalGradeEstimate U ν 1 ε r o E q) (K : S) :
    (E K).val=P T K.val := by
  let y : S := ⟨P T K.val,projected_gram_symmetric p zero_le_one a s T K.val⟩
  let z := E K-y
  have e := (diag.gram z K).2.symm.trans
    (gibbs_grade_pair p zero_le_one a s T right (diag.grade z) (diag.grade K)).2
  have nz : ((L+1).factorial:ℂ)≠0 := by exact_mod_cast (Nat.factorial_pos (L+1)).ne'
  have u := sub_eq_zero.mpr (mul_left_cancel₀ nz e)
  rw [←sum_sub_distrib] at u
  simp only [←mul_sub] at u
  change (∑ t,conj (z.val t)*z.val t)=0 at u
  simp only [Complex.conj_mul',←Complex.ofReal_pow,←Complex.ofReal_sum,
    Complex.ofReal_eq_zero] at u
  have w : cLength z.val≤0 := by
    unfold cLength cMass
    rw [u,Real.sqrt_zero]
  exact sub_eq_zero.mp (coeff_zero w : (E K).val-y.val=0)

end
end SlabHeat3D.EulerSum
