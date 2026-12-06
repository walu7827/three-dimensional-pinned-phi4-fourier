import SlabHeat3D.BarePartsTime
import SlabHeat3D.BareZeroEndpoint
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open Fin.CommRing
open Matrix
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "Sq" => Matrix J J ℂ
variable {ν : ℝ}
local notation "U" => bareRoot ν n M
local notation "Ph" => Phase n M
local notation "Z" => EuclideanSpace ℝ J
local notation "TG" => Function.HasTemperateGrowth
local notation "γ" => energyNormal J

/-- R9 (78) integrated before the size limit. The zero endpoint is
gone. The upper endpoint is retained with its original positive sign. -/
theorem bare_integrated_parts (hν : 0<ν) (h f : PacketPoint → ℂ) (X : ℝ)
    {L : ℝ} (p : 0≤L) :
    (∫ t in Ioc 0 L,(∫ z : Z,bareForceIntegrand ν h f X t z ∂γ)/(slabVolume n M:ℂ))=
      -(∫ t in Ioc 0 L,bareWorkPair ν h f X t n M)+bareEndpointPair ν h f X L n M := by
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => bare_parts_deriv (n:=n) (M:=M) hν h f X t)
    ((bare_parts_cont hν h f X).intervalIntegrable 0 L)
  rw [intervalIntegral.integral_of_le p,bare_endpoint_zero hν,sub_zero,
    integral_add (bare_integrated_pair hν h f X L).1 (bare_work_integrable hν h f X L)] at e
  rw [←e]
  ring

end
end SlabHeat3D
