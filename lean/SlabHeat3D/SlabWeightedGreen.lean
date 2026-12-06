import SlabHeat3D.SlabGreenStep
import SlabHeat3D.SlabPaths

namespace SlabHeat3D
open Finset Matrix Filter
open scoped Matrix Real Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Matrix
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "Conf" => Field n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
variable {v : Field n M} (hv : ∀ i,0≤v i)
local notation "H" => hartreeMatrix ν g ε v

/-- A single exponent and bound for all sizes and all nonnegative
diagonal increments. The one-step unweighted factor is 6/7 at ν=g=1. -/
def slabDecayRate (ν g : ℝ) := Real.log (1+ν^2/(1+6*g))
def slabStepRatio (ν g : ℝ) := 6*g/(ν^2+6*g)*Real.exp (slabDecayRate ν g)
def slabGreenBound (ν g : ℝ) := (1/(ν^2+6*g))/(1-slabStepRatio ν g)

include hν hg
theorem slab_decay_pos : 0<slabDecayRate ν g :=
  Real.log_pos (lt_add_of_pos_right _ (by positivity))

theorem slab_ratio_range : 0≤slabStepRatio ν g ∧ slabStepRatio ν g<1 := by
  unfold slabStepRatio slabDecayRate
  rw [Real.exp_log (by positivity)]
  constructor
  · positivity
  · field_simp
    nlinarith only [sq_pos_of_pos hν]

theorem slab_green_bound_pos : 0<slabGreenBound ν g :=
  div_pos (by positivity) (sub_pos.mpr (slab_ratio_range hν hg).2)

include he hv
theorem slab_green_expansion (k : ℕ) :
    H⁻¹=(∑ l ∈ Finset.range k,greenStep ν g ε v^l*greenDiagonal ν g ε v)+
      greenStep ν g ε v^k*H⁻¹ :=
  neumann_with_remainder (green_inverse_step hν hg he hv) k

/-- R4, proof of (28). The distance is the shortest walk in slabBondEnds.
The estimate includes the free faces and arbitrary transverse periods. -/
theorem slab_green_weighted_row (i : I) :
    (∑ j,H⁻¹ i j*Real.exp (slabDecayRate ν g*slabDistance i j))≤slabGreenBound ν g :=
  weighted_neumann_bound slabDistance slab_distance_triangle (slab_decay_pos hν hg).le
    (green_inverse_step hν hg he hv) (physical_green_nonnegative hν hg he hv)
    (green_diagonal_nonneg hν hg he hv) (green_step_nonneg hν hg he hv)
    (slab_ratio_range hν hg).1 (slab_ratio_range hν hg).2 (by positivity)
    (green_step_weight hν hg he hv _ (slab_decay_pos hν hg).le)
    (green_diagonal_weight hν hg he hv _) i


end
end SlabHeat3D
