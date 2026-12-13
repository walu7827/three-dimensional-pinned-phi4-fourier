import SlabHeat3D.Crossing231Trace
import SlabHeat3D.FrequencyRays
import SlabHeat3D.SlabRayLaw
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
open scoped NNReal ENNReal Real Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8192

open PacketTopology
open scoped ComplexConjugate SchwartzMap FourierTransform
variable {ν ℓ r : ℝ} (hν : 0<ν) {m : ℕ → ℕ} [∀ n,NeZero (m n)]
    {ε : ℕ → ℝ} (he : ∀ n,0≤ε n) (hs : ∀ n,3*ε n<ν^4)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hm : Tendsto m atTop atTop) (hl : 0<ℓ) (hr : 0<r)
    (g : 𝓢(ℝ,ℂ)) (hg : HasCompactSupport (fun u : ℝ => (𝓕 g) u))
    (hg1 : (∫ u,‖g u‖^2)=1)
local notation "U" => fun n => hartreeEnergyRoot n (m n) hν zero_le_one (he n) (hs n)
local notation "H" => fun n => covariance230 (U n) (r/ε n^2)
local notation "z" => fun n q s => frameLabel n (m n) q s
local notation "v" => fun n q s => slabPacket (wrappedWindow g n) (z n q s)

def spin231 (ν ℓ r : ℝ) (x : PacketPoint) (s : Bool) :=
  zeroCollisionStep ν ℓ (ℓ*x.1) r (if s then x.2 else reflectNormal x.2)

include hm scale hl hr hg hg1 in
/-- The exceptional set at each fixed time has zero frame mass. A ray
stopped exactly at a hit lands at an endpoint. Use invariance of the
billiard flow to remove these endpoints for each polarization. -/
theorem rays231 (s : Bool) :
    ∀ᵐ q ∂frameLaw,Tendsto (fun n =>
      cLength (packetResidual (H n) (spin231 ν ℓ r (framePoint q) s) (v n q s))) atTop (𝓝 0) := by
  have h := frame_point_law.quasiMeasurePreserving.ae
    ((slab_ray_law hν (div_pos hr hl).le (!s)).quasiMeasurePreserving.ae frequency_regular)
  filter_upwards [frame_grid_limit hm,frame_nongrazing,h] with q i k a
  rcases q with ⟨w,X,y,b⟩
  obtain ⟨k,e,hk⟩ := k
  change (k:WaveCircle)=w at e
  subst w
  change slabRay ν (!s) (r/ℓ) (X,(k:WaveCircle),unitAngle y,unitAngle b) ∈ bulkRegular at a
  rw [slabRay,ray_count_coe,ray_leg_coe] at a
  let D := limitingNormalMass ν (unitAngle y) (unitAngle b)
  let L := endpointLeg D X (!s) k (r/ℓ)
  have j : rayPosition D X (r/ℓ) (!s) k L ∈ Ioo (0:ℝ) 1 := a.1
  have gap : rayGap D X (r/ℓ) (!s) k L ∈ Ioo (0:ℝ) 1 := by
    unfold rayPosition firstSpan at j
    split at j
    · constructor <;> linarith [j.1,j.2]
    · exact j
  exact covariance_packet230 hν he hs scale (fun n => cellFace (m n) ((k:WaveCircle),X,y,b))
    i.2.2.1 i.2.2.2 g hg s hk i.1 i.2.1 hg1 hl hr L gap

end
end SlabHeat3D
