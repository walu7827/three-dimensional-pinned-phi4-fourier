import SlabHeat3D.ShortPeriodicLimit
import SlabHeat3D.SourceFaceFrame
import SlabHeat3D.FaceFejerEnergy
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

/-- R13 (115), fixed η and short cutoff. The source is read up to Bn. -/
theorem face_periodic_return (hl : 0<ℓ) {B L : ℝ} (hb : 0≤B) (p : 0≤L) (η : ℝ) :
    ∀ r : ℝ,0<r → ∀ᶠ j in atTop,∀ᶠ n in atTop,∃ s : 3*ε n<ν^4,
      let H := hartreeEnergyRoot n (m n) hν zero_le_one (he n) s
      shortTestGap H ν (ε n) B L (η/n) (faceHessian H (η/n))
        (slabQuantize (faceFejer ν ℓ η ℓ j))<r := by
  intro r rp
  apply short_periodic_tail hν he scale (B:=B) (L:=L) (η:=η)
    (fun n H => faceHessian H (η/n)) (fun j _ => slabQuantize (faceFejer ν ℓ η ℓ j))
  intro e a s t
  let H := fun n => hartreeEnergyRoot n (m n) hν zero_le_one (a n) (s n)
  refine short_periodic_limit hν a s t hb p η (fun n => faceHessian (H n) (η/n))
    (faceFejer ν ℓ η ℓ) (by norm_num : (0:ℝ)≤1/2)
    (Eventually.of_forall fun n => face_hessian_bound hν zero_le_one (a n) (s n) _)
    (fun j => (source_face_hs hν a s t hl hm η (faceFejer ν ℓ η ℓ j)).sqrt) ?_ r rp
  simpa only [Real.sqrt_zero] using (face_fejer_energy_limit hν ℓ η ℓ).sqrt

end
end SlabHeat3D
