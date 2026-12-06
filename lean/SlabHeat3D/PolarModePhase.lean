import SlabHeat3D.ModeSymmetries
import SlabHeat3D.RowCharacter
namespace SlabHeat3D
open Finset MeasureTheory Set Filter Fin.CommRing PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate SchwartzMap
variable {n M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "N" => Fin (n+1)

private theorem mode_entry (t : SlabMode) (a b : J) :
    modeMatrix t a b=(if packetMomentum a=t.output ∧
      b=energyIndex t.input (packetSite a+modeStep t n M) then
      t.coeff (rowPosition (packetSite a).1) else 0) := by
  simp only [modeMatrix,←ite_and]

/-- A transpose reads the coefficient at the old output. On the new
output grid this is an offset by minus the old normal shift. -/
theorem polar_mode_transpose (u : ScalarMode) (s i j : Bool) (a b : J) :
    let t := polarMode u s i j
    modeMatrix t b a=rowPhase u.position (-t.normal) n*modeMatrix (transposeMode t) a b := by
  intro t
  rw [mode_entry,mode_entry,if_congr (transpose_mode_support t a b) rfl rfl]
  split
  next h =>
    have e := ((index_eq_iff _ _ _).mp h.2).2
    rw [e]
    change t.coeff (rowPosition ((packetSite a).1+((-t.normal:ℤ):N)))=
      _*t.coeff (rowPosition (packetSite a).1)
    simp only [t,polarMode,row_character_shift]
    ring
  next => rw [mul_zero]

/-- Reflection sends r to n-r. With denominator n+1 there is exactly
one extra negative grid step relative to 1-X. -/
theorem polar_mode_mirror (u : ScalarMode) (s i j : Bool) (a b : J) :
    let t := polarMode u s i j
    (-modeMatrix t (packetMirror a) (packetMirror b))=
      rowPhase u.position (-1) n*modeMatrix (oddMirrorMode t) a b := by
  intro t
  rw [mode_entry,mode_entry,if_congr (mirror_mode_support t a b) rfl rfl]
  split
  · rw [(mirror_index_read a).2]
    change -t.coeff (rowPosition (packetSite a).1.rev)=
      _*(-t.coeff (1-rowPosition (packetSite a).1))
    simp only [t,polarMode,row_character_mirror]
    ring
  · simp

end
end SlabHeat3D
