import SlabHeat3D.CollisionWidth
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
/-- R6 between (53) and (54). Only the two-against-two regularized
collision form remains. Identification with the prescribed regular
surface measure is a separate step. -/
theorem resonance_time_limit {ν ℓ : ℝ} (p : 0<ν) (h : 0≤ℓ) (l q : ℝ) :
    Tendsto (fun η => (-9*(π:ℂ)/16)*(∫ X in (0:ℝ)..1,regularizedCollision ν ℓ l q η X))
      (𝓝[>] 0) (𝓝 (∫ u in Ioi (0:ℝ),averagedFour ν ℓ l q u)) := by
  apply (two_pair_limit p h l q).congr'
  filter_upwards [self_mem_nhdsWithin] with η e
  rw [six_resonances,(collision_width_formula p e ℓ l q).2]
  ring

end
end SlabHeat3D
