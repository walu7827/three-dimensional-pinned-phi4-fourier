import SlabHeat3D.Crossing231Bound
import SlabHeat3D.Crossing232Scale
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

variable {E I : ∀ n,SlabCoord (Site n (m n)) → SlabCoord (Site n (m n)) → ℂ}
  {K L : ℝ} (p : 0≤K) (b : ∀ᶠ n in atTop,PairBound (E n) K)
  (q : 0≤L) (d : ∀ᶠ n in atTop,PairBound (I n) L)
local notation "vRead" => fun (n : ℕ) B (t : ℝ) => reversedQuadraticTrace (bracket230 (U n) t) B

include scale hm hl hr hg hg1 b p q d in
/-- R25, insertion of (231) into the two terms of (229). The
normal-current integrand is dominated by the finite-time trace bound.
The two diagonal symbols are independent of observation time. -/
theorem volume_bath232
    (e : ∀ s,∀ᵐ x ∂frameLaw,Tendsto (fun n =>
      diagonal231 (E n) (wrappedWindow g n) (z n x s)) atTop
      (𝓝 (polar231 storage231 (framePoint x) s)))
    (i : ∀ s,∀ᵐ x ∂frameLaw,Tendsto (fun n =>
      diagonal231 (I n) (wrappedWindow g n) (z n x s)) atTop
      (𝓝 (polar231 (current231 ν) (framePoint x) s))) :
    Tendsto (fun n => volumeFlux232 n (vRead n (E n)) (vRead n (I n)) (r/ε n^2)) atTop
      (𝓝 (bathAverage ν (freeExit ν ℓ) r)) := by
  refine limit232 hν hl he scale hr (fun n => vRead n (E n)) (fun n => vRead n (I n))
    (volume_pair231 hν he hs scale hm hl hr g hg hg1 p b storage_cont231 e) ?_
    (K:=1/2*L) ?_
  · intro t ht
    exact volume_pair231 hν he hs scale hm hl ht.1 g hg hg1 q d (current_cont231 hν) i
  · filter_upwards [d] with n hn
    exact ⟨trace_cont231 _ _,fun t _ => trace_bound231 hν (he n) (hs n) q hn t⟩

end
end SlabHeat3D
