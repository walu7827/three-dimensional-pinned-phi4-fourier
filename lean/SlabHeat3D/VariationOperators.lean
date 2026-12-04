import SlabHeat3D.RowVariations
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

local notation "W" => Set.Icc (0:ℝ) 1

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Squared Euclidean operator estimate for a rectangular tensor array. -/
def ArrayOperatorBound (A : ι → κ → ℝ) (R : ℝ) : Prop :=
  ∀ x : κ → ℝ,(∑ i,(∑ j,A i j*x j)^2)≤R^2*∑ j,x j^2

theorem array_bound_div {A : ι → κ → ℝ} {r R : ℝ} (hr : 0<r)
    (a : ArrayOperatorBound A (r*R)) : ArrayOperatorBound (fun i j => A i j/r) R := by
  intro x
  simp_rw [div_mul_eq_mul_div,←Finset.sum_div,div_pow,←Finset.sum_div]
  rw [div_le_iff₀ (by positivity : 0<r^2)]
  exact (a x).trans_eq (by ring)

variable {ε C R : ℝ} (he : 0≤ε) (hc : 0≤C) (hr : C≤R)
    (f : ι → κ → ℝ → ℝ)
    (row : ∀ i,RowVariations ε C (f i))
    (col : ∀ j,RowVariations ε C (fun i => f i j))
include he hc hr row col

theorem derivative_operators {h : ℝ} (hh : h ∈ W) :
    ArrayOperatorBound (fun i j => derivWithin (f i j) W h) (ε*R) ∧
    ArrayOperatorBound (fun i j => iteratedDerivWithin 2 (f i j) W h) (ε^2*R) := by
  have hp := hc.trans hr
  have a := mul_le_mul_of_nonneg_left hr he
  have b := mul_le_mul_of_nonneg_left hr (sq_nonneg ε)
  exact ⟨absolute_rows_operator _ (mul_nonneg he hp)
    (fun i => ((row i).2 h hh).1.trans a) (fun j => ((col j).2 h hh).1.trans a),
    absolute_rows_operator _ (mul_nonneg (sq_nonneg ε) hp)
    (fun i => ((row i).2 h hh).2.trans b) (fun j => ((col j).2 h hh).2.trans b)⟩

theorem endpoint_operators :
    ArrayOperatorBound (fun i j => f i j 1-f i j 0) (ε*R) ∧
    ArrayOperatorBound (fun i j => f i j 1-f i j 0-derivWithin (f i j) W 0) (ε^2*R) := by
  have hp := hc.trans hr
  have a := mul_le_mul_of_nonneg_left hr he
  have b := mul_le_mul_of_nonneg_left hr (sq_nonneg ε)
  exact ⟨absolute_rows_operator _ (mul_nonneg he hp)
    (fun i => (row_variation_endpoints hc (row i)).1.trans a)
    (fun j => (row_variation_endpoints hc (col j)).1.trans a),
    absolute_rows_operator _ (mul_nonneg (sq_nonneg ε) hp)
    (fun i => (row_variation_endpoints hc (row i)).2.trans b)
    (fun j => (row_variation_endpoints hc (col j)).2.trans b)⟩

end
end SlabHeat3D
