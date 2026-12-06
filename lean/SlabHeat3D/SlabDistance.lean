import SlabHeat3D.SlabGreenComparison
import Mathlib.Data.ZMod.ValMinAbs
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Real Topology

open scoped Matrix
variable {n M : ℕ}
local notation "I" => Site n M
local notation "Conf" => Field n M

/-- Normal displacement has no wrap. Both transverse displacements
use a shortest signed representative, including the even-period tie. -/
def slabSteps (i j : I) : ℕ :=
  ((j.1.val:ℤ)-i.1.val).natAbs+(j.2.1-i.2.1).valMinAbs.natAbs+(j.2.2-i.2.2).valMinAbs.natAbs

def slabDistance (i j : I) : ℝ := slabSteps i j

theorem slab_steps_self (i : I) : slabSteps i i=0 := by simp [slabSteps]

theorem slab_steps_symm (i j : I) : slabSteps i j=slabSteps j i := by
  have e (a b : ZMod M) : (b-a).valMinAbs.natAbs=(a-b).valMinAbs.natAbs := by
    rw [←neg_sub a b,ZMod.natAbs_valMinAbs_neg]
  rw [slabSteps,slabSteps,←neg_sub (i.1.val:ℤ) (j.1.val:ℤ),Int.natAbs_neg,e i.2.1,e i.2.2]

theorem slab_steps_triangle (i j k : I) : slabSteps i k≤slabSteps i j+slabSteps j k := by
  have e (a b c : ZMod M) : (c-a).valMinAbs.natAbs≤
      (b-a).valMinAbs.natAbs+(c-b).valMinAbs.natAbs := by
    rw [show c-a=(b-a)+(c-b) by abel]
    exact (ZMod.natAbs_valMinAbs_add_le _ _).trans (Int.natAbs_add_le _ _)
  unfold slabSteps
  have a := Int.natAbs_add_le ((j.1.val:ℤ)-i.1.val) ((k.1.val:ℤ)-j.1.val)
  rw [show (j.1.val:ℤ)-i.1.val+(k.1.val-j.1.val)=k.1.val-i.1.val by ring] at a
  have b := e i.2.1 j.2.1 k.2.1
  have c := e i.2.2 j.2.2 k.2.2
  omega

theorem slab_distance_self (i : I) : slabDistance i i=0 := by simp [slabDistance,slab_steps_self]

theorem slab_distance_nonneg (i j : I) : 0≤slabDistance i j := Nat.cast_nonneg _

theorem slab_distance_triangle (i j k : I) :
    slabDistance i k≤slabDistance i j+slabDistance j k := by
  unfold slabDistance
  exact_mod_cast slab_steps_triangle i j k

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
end SlabHeat3D
