import SlabHeat3D.Multi194Physical
import SlabHeat3D.Multi194Change
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Filter
open scoped Matrix Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)

variable {k l : ℕ}
local notation "X" => ComplexSlots J l
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s

open Fin.CommRing

local notation "γ" => gibbs n M ν 1 ε
local notation "P" => tensorEntry (chartEntry U)

theorem action194 (k : ℕ) (second : Bool) (K : X) :
    multi194 p a s k second K=
      act194 (arraySandwich P P (fun x y =>
        ∑ q ∈ others194 k l,matrix194 p a s q second x y)) K := by
  rw [←sandwich194,multi194]
  congr 1
  funext x
  simp only [act194,Finset.sum_apply,Complex.ofReal_sum,sum_mul]
  exact sum_comm

theorem lower_action194 (lt : k<l) (K : X) :
    multi194 p a s k false K=act194 (energyAppellGram U γ) K := by
  rw [action194,lower_chart194 p a s lt]

end
end SlabHeat3D.EulerSum
