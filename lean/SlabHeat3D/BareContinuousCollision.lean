import SlabHeat3D.BareCollisionWidth
import SlabHeat3D.BareDampedLimit
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

open Fin.CommRing Matrix ProbabilityTheory
variable {n M : ℕ} [NeZero M] {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν X L : ℝ}
local notation "I" => Site n M
local notation "V" => slabVolume n M
local notation "Fn" => PacketPoint → ℂ
local notation "Side" => PacketPoint → Bool → ℂ

/-- The time integral in R9 after (79), first on continuous wave slices.
There is no position average and no conjugation on the second test. -/
theorem bare_continuous_collision (p : 0<ν) {h f : Fn}
    (u : Continuous (fun k : SlabWave => h (X,k)))
    (v : Continuous (fun k : SlabWave => f (X,k))) :
    (∫ t in Ioi (0:ℝ),bareInfiniteWork ν h f X t)=
      regularCollisionForm ν p (fun k => h (X,k)) (fun k => f (X,k)) :=
  tendsto_nhds_unique (bare_two_pair_limit p u v) (bare_width_limit p u v)

end
end SlabHeat3D
