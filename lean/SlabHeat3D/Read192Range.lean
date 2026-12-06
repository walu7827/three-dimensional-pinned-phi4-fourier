import SlabHeat3D.ForwardEnergyRoot
namespace SlabHeat3D.EulerSum
open Finset Set Matrix
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "Mat" => Matrix S S ℝ
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "K" => physicalHartree n M p zero_le_one a s

/-- Support in the actual slab metric, including its two open faces. -/
def range192 (r : ℕ) (A : Mat) : Prop :=
  ∀ i j,r<slabSteps i j → A i j=0

theorem product_range192 {r d : ℕ} {A B : Mat} (h : range192 r A) (b : range192 d B) :
    range192 (r+d) (A*B) := by
  intro i j far
  rw [mul_apply]
  refine sum_eq_zero fun k _ => ?_
  have t := slab_steps_triangle i k j
  by_cases e : r<slabSteps i k
  · rw [h i k e,zero_mul]
  · rw [b k j (by omega),mul_zero]

theorem polynomial_range192 (P : Polynomial ℝ) :
    range192 P.natDegree (Polynomial.aeval K P) := by
  have pow (d : ℕ) : range192 d (K^d) := by
    induction d with
    | zero =>
      intro i j far
      have ne : i≠j := by rintro rfl; simp [slab_steps_self] at far
      rw [pow_zero,one_apply_ne ne]
    | succ d ih =>
      rw [pow_succ]
      exact product_range192 ih (fun i j h => stiffness_bond_support i j h)
  intro i j far
  rw [Polynomial.aeval_eq_sum_range,Matrix.sum_apply]
  refine sum_eq_zero fun d hd => ?_
  have lt := mem_range.mp hd
  rw [Matrix.smul_apply,pow d i j (by omega),smul_zero]

/-- Use the spectral operator error directly in the Euclidean row estimates. -/
theorem array192 {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {A : Matrix ι κ ℝ} {δ : ℝ} (h : ‖A‖≤δ) : ArrayOperatorBound A δ := by
  intro x
  let y := (EuclideanSpace.equiv κ ℝ).symm x
  have e := (A.l2_opNorm_mulVec y).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  have b := pow_le_pow_left₀ (norm_nonneg _) e 2
  rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq] at b
  simp only [Real.norm_eq_abs,sq_abs] at b
  exact b

end
end SlabHeat3D.EulerSum
