import SlabHeat3D.SlabWeightedGreen
import SlabHeat3D.Bonded.Base
import SlabHeat3D.Bonded.HartreeSlab
import SlabHeat3D.Bonded.Slab
import SlabHeat3D.Bonded.SlabDistance
import SlabHeat3D.Bonded.SlabGreenComparison
import SlabHeat3D.Bonded.SlabGreenStep
import SlabHeat3D.Bonded.SlabStiffnessRows
namespace SlabHeat3D.Bonded
open Finset Matrix Filter
open scoped Matrix Real Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Matrix
variable {n M : ℕ} [NeZero M]
variable [BondWeights n]
local notation "I" => Site n M
local notation "Conf" => Field n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
variable {v : Field n M} (hv : ∀ i,0≤v i)
local notation "H" => hartreeMatrix ν g ε v

include hν hg
include he hv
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
end SlabHeat3D.Bonded
