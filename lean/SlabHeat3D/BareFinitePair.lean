import SlabHeat3D.BarePeriodicRows
import SlabHeat3D.BareNormalProjection
import SlabHeat3D.BareCrossChart
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open Fin.CommRing
open Matrix
variable {n M : ℕ} [NeZero M] {ν : ℝ}
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "U" => bareRoot ν n M
local notation "aRow" => (fun i : I => energyTestRow U (siteTestRow i))

local notation "Z" => EuclideanSpace ℝ J
local notation "γ" => energyNormal J

/-- Both slots evaluated on the same physical bare Gaussian sample.
The energy law is standard and there is no momentum reversal in (77). -/
def bareForceIntegrand (ν : ℝ) (h f : PacketPoint → ℂ) (X t : ℝ) (z : Z) :=
  let x := decodeEnergy (bareRoot ν n M)⁻¹ (fun i => z i)
  bareQuadratic ν h X x*bareSecondForce ν f X t x

/-- Finite periodic side of R9 (77), at the original time and per site.
The output is exactly the matrix used earlier in short_periodic_read. -/
theorem bare_finite_pair (hν : 0<ν) (h f : PacketPoint → ℂ) (X t : ℝ) :
    Integrable (bareForceIntegrand ν h f X t) γ ∧
    (∫ z : Z,bareForceIntegrand ν h f X t z ∂γ)/(slabVolume n M:ℂ)=
      normalWickPair (n:=n) (M:=M) (bareBranchBoard h X)
        (periodicOutput ν (bareBranchBoard f X) t) := by
  have s : (3:ℝ)*0<1^4 := by norm_num
  have a := normal_projection_pair zero_lt_one (le_refl (0:ℝ)) s (bareBranchBoard h X)
    (bareCrossMatrix (bareBranchBoard f X) (barePositionAt ν t) (bareUnitAt ν t) aRow)
    _ (bare_second_continuous hν f X t) (bare_second_projection hν f X t s)
  have e : bareForceIntegrand ν h f X t=fun z : Z =>
      wickTwo (bareBranchBoard h X) (fun i => z i)*
        bareSecondForce ν f X t (decodeEnergy U⁻¹ (fun i => z i)) := by
    funext z
    simp only [bareForceIntegrand,bareQuadratic,chart_decode_energy _ _ (bare_inverse_id hν).2.1]
  rw [e,normalWickPair,←bare_periodic_output hν]
  exact ⟨a.1,congrArg (· /(slabVolume n M:ℂ)) a.2⟩

end
end SlabHeat3D
