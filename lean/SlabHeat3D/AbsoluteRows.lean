import SlabHeat3D.CrossingSum
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false


variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private theorem weighted_row_sq (f x : κ → ℝ) :
    (∑ j,f j*x j)^2≤(∑ j,|f j|)*∑ j,|f j| *x j^2 := by
  have d (j : κ) : Real.sqrt |f j|^2=|f j| := Real.sq_sqrt (abs_nonneg _)
  have e (j : κ) : Real.sqrt |f j| *(Real.sqrt |f j| *|x j|)=|f j*x j| := by
    rw [←mul_assoc,←sq,d,abs_mul]
  have a := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun j => Real.sqrt |f j|) (fun j => Real.sqrt |f j| *|x j|)
  simp only [e,mul_pow,d,sq_abs] at a
  rw [←sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) 2).trans a

/-- Squared Hilbert norm version of the row and column sum test.
The finite index sets may have different sizes. -/
theorem absolute_rows_operator (f : ι → κ → ℝ) {R : ℝ} (hn : 0≤R)
    (row : ∀ i,(∑ j,|f i j|)≤R) (col : ∀ j,(∑ i,|f i j|)≤R) (x : κ → ℝ) :
    (∑ i,(∑ j,f i j*x j)^2)≤R^2*∑ j,x j^2 := by
  calc
    _≤∑ i,R*∑ j,|f i j| *x j^2 := Finset.sum_le_sum (fun i _ =>
      (weighted_row_sq (f i) x).trans (mul_le_mul_of_nonneg_right (row i)
        (Finset.sum_nonneg (fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)))))
    _≤_ := by
      rw [←Finset.mul_sum,Finset.sum_comm,sq R,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hn
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      rw [←Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (col j) (sq_nonneg _)

end
end SlabHeat3D
