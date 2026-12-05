import SlabHeat3D.RayReturnLimit
import SlabHeat3D.RaySelfPair
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped SchwartzMap
variable {ν ℓ : ℝ} (hν : 0<ν) {m : ℕ → ℕ} [∀ n,NeZero (m n)]
    {ε : ℕ → ℝ} (he : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hm : Tendsto m atTop atTop)
include scale hm

/-- R13 (115), second bullet. Both branches come from the actual
positive ray. The last contraction is the one in R9 §3. -/
theorem face_ray_return (hl : 0<ℓ) {B L : ℝ} (hb : 0≤B) (p : 0≤L) (η : ℝ) :
    let f := fun x => faceImpactSymbol ν ℓ η ℓ x true
    RayShortReturn (m:=m) hν he B L η (fun n H => faceHessian H (η/n)) (branchMatrix f) ∧
    ∀ᵐ X ∂cellLaw,Integrable (fun k : SlabWave => raySelfPair ν f (X,k)) waveLaw ∧
      (∫ k : SlabWave,raySelfPair ν f (X,k) ∂waveLaw)=0 := by
  have h (l : ℝ) : RayMatrixLimit l (fun n _ x => slabSymbol (faceFejer ν ℓ η ℓ n) x)
      (fun _ => branchMatrix (fun x => faceImpactSymbol ν ℓ η ℓ x true)) := by
    rw [←ray_face_branch]
    exact ray_face_input hν ℓ η l
  exact ⟨ray_return_limit hν he hm (h _) (face_bare_return hν he scale hm hl hb p η),
    ray_self_cancel hν (h 0)⟩

theorem packet_ray_return {B L : ℝ} (hb : 0≤B) (p : 0≤L) (η : ℝ)
    (g : 𝓢(ℝ,ℂ)) (hg : (∫ x,‖g x‖^2)=1)
    (f : C(PacketPoint,ℂ)) (hf : MirrorOddSymbol f) :
    let a := reflectedBulkSymbol ν B η f
    RayShortReturn (m:=m) hν he B L η
      (fun n H => bulkHessian H (packetHessian (wrappedWindow g n) f) B (η/n)) (branchMatrix a) ∧
    ∀ᵐ X ∂cellLaw,Integrable (fun k : SlabWave => raySelfPair ν a (X,k)) waveLaw ∧
      (∫ k : SlabWave,raySelfPair ν a (X,k) ∂waveLaw)=0 :=
  ⟨ray_return_limit hν he hm (ray_bulk_input hν hb η _ f)
      (packet_bare_return hν he scale hm hb p η g hg f hf),
    ray_self_cancel hν (ray_bulk_input hν hb η 0 f)⟩

end
end SlabHeat3D
