import SlabHeat3D.BareReturnLimit
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Matrix SchwartzMap
variable {ν ℓ : ℝ} (hν : 0<ν) {m : ℕ → ℕ} [∀ n,NeZero (m n)]
    {ε : ℕ → ℝ} (he : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hm : Tendsto m atTop atTop)
include scale hm

/-- R13 (115), face input, through the diagonal reading in R9 (77). -/
theorem face_bare_return (hl : 0<ℓ) {B L : ℝ} (hb : 0≤B) (p : 0≤L) (η : ℝ) :
    BareReturn (m:=m) hν he B L η (fun n H => faceHessian H (η/n))
      (fun j x => slabSymbol (faceFejer ν ℓ η ℓ j) x) :=
  bare_return_limit hν he hb p hm (fun j => slab_symbol_continuous (faceFejer ν ℓ η ℓ j))
    (face_frozen_return hν he scale hm hl hb p η)

/-- The same polynomial serves the physical source and frozen Wick test
for the reflected packet input. Its input order is still fixed in (77). -/
theorem packet_bare_return {B L : ℝ} (hb : 0≤B) (p : 0≤L) (η : ℝ)
    (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (f : C(PacketPoint,ℂ)) (hf : MirrorOddSymbol f) :
    BareReturn (m:=m) hν he B L η
      (fun n H => bulkHessian H (packetHessian (wrappedWindow g n) f) B (η/n))
      (fun j x => slabSymbol (bulkFejer ν B η f j) x) :=
  bare_return_limit hν he hb p hm (fun j => slab_symbol_continuous (bulkFejer ν B η f j))
    (packet_frozen_return hν he scale hm hb p η g hg f hf)

end
end SlabHeat3D
