import SlabHeat3D.Parts152Source
import SlabHeat3D.Parts152Power
import SlabHeat3D.Parts152Sum
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix ComplexConjugate Topology Interval SchwartzMap FourierTransform
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
variable {B : ℝ}
variable {D : ℝ} (hd : 0≤D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤D*m n)
variable (hl : 0<ℓ) (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
variable {α δ : ℝ}
local notation "wₙ" => wrappedWindow g

include scale hd aspect hl
theorem r17_152_generator_face (hb : 0≤B) :
    Result152 (m:=m) p a B (fun n _ V η => Matrix.of (faceHessian V (η/n))) := by
  have hm := clock_transverse_growth hd m aspect
  exact result152 p a _ (small152 p a scale hl hm hb _ (fun _ b s q => face151 p b s q hl hm))

include hg
theorem r17_152_generator_packet (hb : 0≤B) (f : C(PacketPoint,ℂ)) (hf : MirrorOddSymbol f) :
    Result152 (m:=m) p a B (fun n _ V η => Matrix.of
      (bulkHessian V (packetHessian (wₙ n) f) B (η/n))) :=
  result152 p a _ (small152 p a scale hl (clock_transverse_growth hd m aspect) hb _
    (fun _ b s q => packet151 p b s q hd aspect hl g hg hb f hf))

/-- The fixed-frequency smallness of the harmonic generator after
(152), on the six mirror odd same-site pairs of the combined input
before its outer test limit. -/
theorem r17_152_generator (ha : 0<α) (d : 0<δ) (hb : δ≤B)
    (β : FixedProduct (ℓ*B) → 𝓢(ℝ,ℂ)) (l : List (FixedProduct (ℓ*B))) :
    Result152 (m:=m) p a B (fun n e V η => Matrix.of
      (totalInput V (wₙ n) (α*e^2) δ B η β l)) :=
  result152 p a _ (small152 p a scale hl (clock_transverse_growth hd m aspect) (d.le.trans hb) _
    (fun _ b s q => total151 p b s q hd aspect hl g hg ha d hb β l))

end
end SlabHeat3D.EulerSum
