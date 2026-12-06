import SlabHeat3D.RowTaylor
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

local notation "W" => Set.Icc (0:ℝ) 1

variable {δ : Type*} [Fintype δ]

/-- Absolute row sums at a common interpolation point, with genuine
derivatives on the entire closed interval. -/
def RowVariations (ε C : ℝ) (f : δ → ℝ → ℝ) : Prop :=
  (∀ j,TwiceAlong (f j) (derivWithin (f j) W) (iteratedDerivWithin 2 (f j) W)) ∧
  ∀ t ∈ W,(∑ j,|derivWithin (f j) W t|)≤ε*C ∧
    (∑ j,|iteratedDerivWithin 2 (f j) W t|)≤ε^2*C

theorem row_variations_of_formula (f d e : δ → ℝ → ℝ)
    (a : ∀ j,TwiceAlong (f j) (d j) (e j)) {ε C : ℝ}
    (bound : ∀ t ∈ W,(∑ j,|d j t|)≤ε*C ∧ (∑ j,|e j t|)≤ε^2*C) :
    RowVariations ε C f := by
  refine ⟨fun j => twice_along_canonical (a j),?_⟩
  intro t ht
  have b (j : δ) := (twice_along_values (a j)).1 ht
  have c (j : δ) := (twice_along_values (a j)).2 ht
  simp_rw [b,c]
  exact bound t ht

theorem row_variation_endpoints {f : δ → ℝ → ℝ} {ε C : ℝ} (hc : 0≤C)
    (a : RowVariations ε C f) :
    (∑ j,|f j 1-f j 0|)≤ε*C ∧
    (∑ j,|f j 1-f j 0-derivWithin (f j) W 0|)≤ε^2*C := by
  constructor
  · simpa only [mul_one] using row_increment f (fun j => derivWithin (f j) W)
      (fun j t ht => (a.1 j t ht).1) (fun t ht => (a.2 t ht).1) (show (1:ℝ) ∈ W by simp)
  · exact row_taylor f _ _ a.1 (mul_nonneg (sq_nonneg ε) hc) (fun t ht => (a.2 t ht).2)

end
end SlabHeat3D
