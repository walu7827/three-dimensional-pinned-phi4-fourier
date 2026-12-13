import SlabHeat3D.Crossing231Limit
import SlabHeat3D.ZeroCollisionVector
import SlabHeat3D.FrameReflections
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

open private step_product_bound from SlabHeat3D.SourceSpacePair
open private normal_neg_preserving from SlabHeat3D.FrameReflections

def polar231 (f : PacketPoint → ℂ) (x : PacketPoint) (s : Bool) :=
  f (x.1,if s then x.2 else reflectNormal x.2)

private theorem half231 (R : FrameSpace → FrameSpace) (m : MeasurePreserving R frameLaw frameLaw)
    (G : FrameSpace → ℂ) (i : Integrable G frameLaw) :
    (1/2:ℂ)*(∫ q,G q+G (R q) ∂frameLaw)=∫ q,G q ∂frameLaw := by
  have j : Integrable (fun q => G (R q)) frameLaw := m.integrable_comp_of_integrable i
  have e : (∫ q,G (R q) ∂frameLaw) = ∫ q,G q ∂frameLaw :=
    (integral_map m.aemeasurable (show AEStronglyMeasurable G (Measure.map R frameLaw) from
      m.map_eq.symm ▸ i.aestronglyMeasurable)).symm.trans (by rw [m.map_eq])
  rw [integral_add i j,e]
  ring

include hν in
theorem polar_integral231 (ℓ r : ℝ) {f : PacketPoint → ℂ} (c : Continuous f) :
    (1/2:ℂ)*(∫ q,∑ s,spin231 ν ℓ r (framePoint q) s*polar231 f (framePoint q) s
      ∂frameLaw) = zeroCollisionPair ν ℓ r f := by
  let R := fun q : FrameSpace => (-q.1,q.2)
  have m : MeasurePreserving R frameLaw frameLaw :=
    normal_neg_preserving.prod (MeasurePreserving.id _)
  let A := fun x : PacketPoint => f x*zeroCollisionField ν ℓ (r,x)
  let G := fun q => A (framePoint q)
  have ma : Measurable A := c.measurable.mul
    ((zero_collision_meas hν ℓ).comp (measurable_const.prodMk measurable_id))
  obtain ⟨K,b⟩ := packet_symbol_bounded c
  have ia : Integrable A (cellLaw.prod waveLaw) :=
    Integrable.of_bound ma.aestronglyMeasurable _ (step_product_bound hν ℓ r b)
  have i : Integrable G frameLaw := frame_point_law.integrable_comp_of_integrable ia
  have w : (∫ q,G q ∂frameLaw)=zeroCollisionPair ν ℓ r f := zero_collision_pair_frame hν ℓ r c
  have y (q : FrameSpace) :
      (∑ s,spin231 ν ℓ r (framePoint q) s*polar231 f (framePoint q) s)=G q+G (R q) := by
    rw [Fintype.sum_bool]
    rw [mul_comm (spin231 _ _ _ _ true),mul_comm (spin231 _ _ _ _ false)]
    rfl
  exact (congrArg ((1/2:ℂ)*·) (integral_congr_ae (ae_of_all frameLaw y))).trans
    ((half231 R m G i).trans w)

include scale hm hl hr hg hg1 in
/-- R25 (231), reducing the two volume traces to the separate
calculations of their diagonal symbols. Both use the same covariance. -/
theorem volume_pair231
    {B : ∀ n,SlabCoord (Site n (m n)) → SlabCoord (Site n (m n)) → ℂ}
    {K : ℝ} (p : 0≤K) (b : ∀ᶠ n in atTop,PairBound (B n) K)
    {f : PacketPoint → ℂ} (c : Continuous f)
    (d : ∀ s,∀ᵐ q ∂frameLaw,Tendsto (fun n =>
      diagonal231 (B n) (wrappedWindow g n) (z n q s)) atTop (𝓝 (polar231 f (framePoint q) s))) :
    Tendsto (fun n => reversedQuadraticTrace (bracket230 (U n) (r/ε n^2)) (B n)) atTop
      (𝓝 (zeroCollisionPair ν ℓ r f)) := by
  have v' := volume_limit231 hν he hs scale hm hl hr g hg hg1 p b (f:=polar231 f) d
  rw [polar_integral231 hν ℓ r c] at v'
  exact v'

end
end SlabHeat3D
