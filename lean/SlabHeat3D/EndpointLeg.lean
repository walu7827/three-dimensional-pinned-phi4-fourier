import SlabHeat3D.PhysicalEndpointRead
import SlabHeat3D.ImpactSymbolBound
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "J" => SlabCoord (Site n M)

/-- Number of walls reached by scaled board time a. At a hit select
the outgoing leg. These times have zero measure in (113). -/
def endpointLeg (d X : ℝ) (s : Bool) (k a : ℝ) : ℕ :=
  ⌊normalTravel d k*a+1-firstSpan (firstWall s k) X⌋₊

theorem endpoint_leg_measurable (d X : ℝ) (s : Bool) (k : ℝ) :
    Measurable (endpointLeg d X s k) :=
  (((measurable_const.mul measurable_id).add measurable_const).sub measurable_const).nat_floor

theorem endpoint_gap {d X k a : ℝ} (hd : 0<d) (hk : Real.sin k≠0)
    (hx : X ∈ Set.Ioo (0:ℝ) 1) (s : Bool) (ha : 0≤a) :
    rayGap d X a s k (endpointLeg d X s k a) ∈ Set.Ioc (0:ℝ) 1 := by
  have u : firstSpan (firstWall s k) X≤1 := by
    unfold firstSpan
    split <;> linarith [hx.1,hx.2]
  have v := mul_nonneg (normal_travel_pos hd hk).le ha
  have b : 0≤normalTravel d k*a+1-firstSpan (firstWall s k) X := by linarith
  have l := Nat.floor_le b
  have r := Nat.lt_floor_add_one (normalTravel d k*a+1-firstSpan (firstWall s k) X)
  unfold rayGap endpointLeg
  constructor <;> linarith

/-- Integrate in a first as allowed after R13 (113). For each fixed
nongrazing ray, delete only its countable set of wall times. -/
theorem endpoint_gap_ae {d X k : ℝ} (hd : 0<d) (hk : Real.sin k≠0)
    (hx : X ∈ Set.Ioo (0:ℝ) 1) (s : Bool) (B : ℝ) :
    ∀ᵐ a ∂volume.restrict (Set.Ioc (0:ℝ) B),
      rayGap d X a s k (endpointLeg d X s k a) ∈ Set.Ioo (0:ℝ) 1 := by
  let hits := fun j : ℕ => (firstSpan (firstWall s k) X+j-1)/normalTravel d k
  have h : ∀ᵐ a ∂(volume : Measure ℝ),a ∉ Set.range hits :=
    by simpa [ae_iff] using (Set.countable_range hits).measure_zero (volume : Measure ℝ)
  filter_upwards [ae_restrict_of_ae h,ae_restrict_mem measurableSet_Ioc] with a ha t
  have v := endpoint_gap hd hk hx s t.1.le
  refine ⟨v.1,v.2.lt_of_ne ?_⟩
  intro e
  apply ha
  refine ⟨endpointLeg d X s k a,(div_eq_iff (normal_travel_pos hd hk).ne').mpr ?_⟩
  unfold rayGap at e
  linarith

end
end SlabHeat3D
