import SlabHeat3D.BareGreen
import SlabHeat3D.Bonded.Base
import SlabHeat3D.Bonded.HartreeSlab
import SlabHeat3D.Bonded.Slab
import SlabHeat3D.Bonded.SlabGreenComparison
namespace SlabHeat3D.Bonded
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Matrix
variable {n M : ℕ} [NeZero M]
variable [BondWeights n]
local notation "I" => Site n M

local notation "Conf" => Field n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)

local notation "K" => hartreeMatrix ν g 0 (0 : Field n M)

include hν hg in
theorem bare_green_positive (i j : I) : 0≤K⁻¹ i j :=
  physical_green_nonnegative hν hg le_rfl (fun _ => le_rfl) i j

end
end SlabHeat3D.Bonded
