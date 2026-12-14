import SlabHeat3D.SlabDistance
import SlabHeat3D.Bonded.Base
import SlabHeat3D.Bonded.HartreeSlab
import SlabHeat3D.Bonded.Slab
import SlabHeat3D.Bonded.SlabGreenComparison
namespace SlabHeat3D.Bonded
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Real Topology

open scoped Matrix
variable {n M : ℕ}
local notation "I" => Site n M
local notation "Conf" => Field n M

variable [NeZero M]

theorem slab_bond_step (e : SlabBond n M) :
    slabSteps (slabBondEnds e).1 (slabBondEnds e).2≤1 := by
  have a : (1:ZMod M).valMinAbs.natAbs≤1 := by
    rw [ZMod.valMinAbs_natAbs_eq_min]
    exact (min_le_left _ _).trans (by rw [ZMod.val_one_eq_one_mod]; exact Nat.mod_le _ _)
  rcases e with ⟨l,b⟩|i|i
  · simp [slabBondEnds,slabSteps]
  · simpa [slabBondEnds,slabSteps,shiftY] using a
  · simpa [slabBondEnds,slabSteps,shiftZ] using a


end
end SlabHeat3D.Bonded
