import SlabHeat3D.FreshRemainder
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false


variable {X Y W : Type*} [Fintype X] [Fintype Y] [Fintype W]

/-- Keep the birth site i until the final synthesis on a free new
leg. The other marked leg may be old or new. -/
def stackedRead (A : Y → X → ℝ) (B : X → Y → ℝ) (g : X → X → ℝ)
    (T : X → Y → W → ℂ) (z : Y) (w : W) (j : X) :=
  ∑ i,(A z i:ℂ)*((g i j:ℂ)*∑ y,(B j y:ℂ)*T i y w)

omit [Fintype W] in
theorem stacked_column (A : Y → X → ℝ) (B : X → Y → ℝ) (g : X → X → ℝ)
    (T : X → Y → W → ℂ) {P D : ℝ} (ha : ArrayOperatorBound A P)
    (hb : ArrayOperatorBound B P) (hg : ∀ i j,|g i j|≤D) (w : W) :
    (∑ z,∑ j,‖stackedRead A B g T z w j‖^2)≤
      P^2*(D^2*(P^2*(∑ i,∑ y,‖T i y w‖^2))) := by
  rw [sum_comm]
  let b := fun i j => ∑ y,(B j y:ℂ)*T i y w
  calc
    _ ≤ ∑ j,P^2*∑ i,‖(g i j:ℂ)*b i j‖^2 :=
      sum_le_sum fun j _ => array_bound_complex ha (fun i => (g i j:ℂ)*b i j)
    _ ≤ _ := by
      rw [←mul_sum,sum_comm,←mul_assoc (D^2), mul_sum _ _ (D^2*P^2)]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply sum_le_sum; intro i _
      rw [mul_assoc]
      apply le_trans _ (mul_le_mul_of_nonneg_left (array_bound_complex hb (fun y => T i y w))
        (sq_nonneg D))
      rw [mul_sum]
      apply sum_le_sum; intro j _
      rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hg i j) _) (sq_nonneg _)

theorem stacked_read_mass (A : Y → X → ℝ) (B : X → Y → ℝ) (g : X → X → ℝ)
    (T : X → Y → W → ℂ) {P D : ℝ} (ha : ArrayOperatorBound A P)
    (hb : ArrayOperatorBound B P) (hg : ∀ i j,|g i j|≤D) :
    (∑ z,∑ w,∑ j,‖stackedRead A B g T z w j‖^2)≤
      P^2*(D^2*(P^2*(∑ i,∑ y,∑ w,‖T i y w‖^2))) := by
  rw [sum_comm]
  have h := sum_le_sum (s:=univ) fun w _ => stacked_column A B g T ha hb hg w
  simp only [←mul_sum] at h
  apply h.trans_eq
  rw [sum_comm (s:=(univ : Finset W))]
  congr 3
  exact sum_congr rfl fun i _ => sum_comm

end
end SlabHeat3D
