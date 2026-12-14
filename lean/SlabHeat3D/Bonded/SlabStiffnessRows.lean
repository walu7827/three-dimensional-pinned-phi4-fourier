import SlabHeat3D.SlabStiffnessRows
import SlabHeat3D.Bonded.Base
import SlabHeat3D.Bonded.HartreeSlab
import SlabHeat3D.Bonded.Slab
import SlabHeat3D.Bonded.SlabGreenComparison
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

theorem stiffness_row_mass (ν g ε : ℝ) (v : Conf) (i : I) :
    (∑ j,hartreeMatrix ν g ε v i j)=ν^2+3*ε*v i := by
  have e := hartree_bilinear ν g ε v (Pi.single i 1) (fun _ => 1)
  have t : slabIncidence *ᵥ (fun _ : I => (1:ℝ))=0 := by
    funext b
    rw [slab_incidence_apply]
    simp
  rw [t,dotProduct_zero,single_dotProduct] at e
  simpa [mulVec,dotProduct,Pi.single_apply,mul_ite] using e

end
end SlabHeat3D.Bonded
