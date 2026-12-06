import SlabHeat3D.Variance44Read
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

include scale
variable {D B : ℝ} (hd : 0≤D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤D*m n)
include hd aspect

theorem r14_127_face (hb : 0<B) (hl : 0<ℓ) :
    LongBound44 (m:=m) p a B (fun _ V ξ => Matrix.of (faceHessian V ξ)) :=
  variance44_limit p a (r14_125_cross_face p a scale hd aspect hb)
    (r14_125_face p a scale hd aspect hb hl)
    (fun n s ξ => face_hessian_mirror p (a n) s ξ)

theorem r14_127_packet (hb : 0<B) (hl : 0<ℓ)
    (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1) (f : C(PacketPoint,ℂ)) (hf : MirrorOddSymbol f) :
    LongBound44 (m:=m) p a B (fun n V ξ => Matrix.of
      (bulkHessian V (packetHessian (wrappedWindow g n) f) B ξ)) :=
  variance44_limit p a (r14_125_cross_packet p a scale hd aspect hb g hg f hf)
    (r14_125_packet p a scale hd aspect hb hl g hg f hf)
    (fun n s ξ => polar_bulk_mirror p (a n) s _ _ _ ξ)

theorem r14_read44_face (hb : 0<B) (hl : 0<ℓ) :
    ReadBound44 (m:=m) p a B (fun _ V ξ => Matrix.of (faceHessian V ξ)) :=
  variance44_read p a hb (r14_127_face p a scale hd aspect hb hl)
    (r14_124_face p a scale hd aspect hb hl)

theorem r14_read44_packet (hb : 0<B) (hl : 0<ℓ)
    (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1) (f : C(PacketPoint,ℂ)) (hf : MirrorOddSymbol f) :
    ReadBound44 (m:=m) p a B (fun n V ξ => Matrix.of
      (bulkHessian V (packetHessian (wrappedWindow g n) f) B ξ)) :=
  variance44_read p a hb (r14_127_packet p a scale hd aspect hb hl g hg f hf)
    (r14_124_packet p a scale hd aspect hb g hg f hf)

end
end SlabHeat3D.EulerSum
