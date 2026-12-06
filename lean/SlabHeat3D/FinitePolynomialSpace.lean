import SlabHeat3D.PolynomialLayers
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace SlabHeat3D
open Function
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def parityPolySpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (d : ℕ) : Submodule ℝ (E → ℝ) where
  carrier := {f | ParityPolynomial E d f}
  zero_mem' := ParityPolynomial.zero _
  add_mem' := fun hf hg => ParityPolynomial.add hf hg
  smul_mem' := fun c _ hf => ParityPolynomial.scale c hf

private def linearEvaluations (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (E →L[ℝ] ℝ) →ₗ[ℝ] (E → ℝ) where
  toFun l := l
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def affineSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Submodule ℝ (E → ℝ) :=
  1 ⊔ LinearMap.range (linearEvaluations E)

private theorem parity_le_affine_power (d : ℕ) : parityPolySpace E d ≤ affineSpace E^d := by
  intro f hf
  change ParityPolynomial E d f at hf
  have h1 : (1:E → ℝ)∈affineSpace E := Submodule.one_le.mp (show (1:Submodule ℝ (E → ℝ))≤_ from le_sup_left)
  have up {k : ℕ} {v : E → ℝ} (h : v∈affineSpace E^k) : v∈affineSpace E^(k+1) := by
    rw [pow_succ]; simpa using Submodule.mul_mem_mul h h1
  induction hf with
  | const c => rw [pow_zero,Submodule.mem_one]; exact ⟨c,rfl⟩
  | zero => exact Submodule.zero_mem _
  | add _ _ hf hg => exact Submodule.add_mem _ hf hg
  | scale c _ hf => exact Submodule.smul_mem _ c hf
  | pad _ hf => exact up (up hf)
  | @factor k g l _ hf =>
    have hl : (l:E → ℝ)∈affineSpace E := (show LinearMap.range (linearEvaluations E)≤affineSpace E from le_sup_right) (show (l:E → ℝ)∈LinearMap.range (linearEvaluations E) from ⟨l,rfl⟩)
    rw [pow_succ']; exact Submodule.mul_mem_mul hl hf

/-- On a finite lattice these are actual finite dimensional spaces of
functions; no degree-dependent Gram estimate is needed for existence. -/
instance parityPolySpace_finite [FiniteDimensional ℝ E] (d : ℕ) :
    FiniteDimensional ℝ (parityPolySpace E d) := by
  have h1 : (1:Submodule ℝ (E → ℝ)).FG := ⟨{1}, by simp [Submodule.one_eq_span]⟩
  have hL : (LinearMap.range (linearEvaluations E)).FG := Module.Finite.iff_fg.mp inferInstance
  letI : FiniteDimensional ℝ (affineSpace E^d : Submodule ℝ (E → ℝ)) :=
    Module.Finite.of_fg ((h1.sup hL).pow d)
  exact FiniteDimensional.of_injective (Submodule.inclusion (parity_le_affine_power (E:=E) d))
    (Submodule.inclusion_injective _)

end
end SlabHeat3D
