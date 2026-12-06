import SlabHeat3D.SourceFrequency
import SlabHeat3D.PhysicalFaceHS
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
variable {ν ℓ : ℝ} (hν : 0<ν) {m : ℕ → ℕ} [∀ n,NeZero (m n)]
    {ε : ℕ → ℝ} (he : ∀ n,0≤ε n) (hs : ∀ n,3*ε n<ν^4)
local notation "unitSpring" => (by norm_num : (0:ℝ)≤1)
local notation "U" => (fun n => hartreeEnergyRoot n (m n) hν unitSpring (he n) (hs n))
variable (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (hl : 0<ℓ) (hm : Tendsto m atTop atTop)
include scale hl

theorem source_face_propagation (g : 𝓢(ℝ,ℂ)) (hg : HasCompactSupport (fun u : ℝ => (𝓕 g) u))
    (hg1 : (∫ u,‖g u‖^2)=1) (η : ℝ) :
    FacePacketPropagation g (fun n => faceHessian (U n) (η/n)) (faceImpactSymbol ν ℓ η ℓ) := by
  intro X hx k hk y z b p hb hy hz s
  rw [face_impact_symbol_ray _ _ _ _ _ hk]
  have e (n : ℕ) :
      initialSlabPacket g (b n) (p n) s k=
        flightInput (slabFlight (n:=n) hν (he n) (hs n) (p n) s k (b n).val g) (p n) := by
    simp only [initialSlabPacket,flightInput,slabFlight,Complex.ofReal_natCast]
  simp_rw [e]
  exact source_face_packet hν he hs scale p hy hz g hg s hk hx hb hg1 hl η

include hm
/-- Fixed-polynomial comparison in (51) at the actual frequency in
R13 after (113). The two sides use exactly the same normalization. -/
theorem source_face_hs (η : ℝ) {ι : Type*} [Fintype ι] (P : ι → SlabMode) :
    Tendsto (fun n => normalizedHSSq (fun i j =>
      faceHessian (U n) (η/n) i j-slabQuantize P i j)) atTop
      (𝓝 (matrixSymbolEnergy (faceSymbolDifference (faceImpactSymbol ν ℓ η ℓ) P))) := by
  obtain ⟨g,hg,hg1⟩ := frame_envelope_exists
  exact (face_polynomial_hs_limit g hg1 hm
    (Eventually.of_forall fun n => face_hessian_bound hν unitSpring (he n) (hs n) _)
    (source_face_propagation hν he hs scale hl g hg hg1 η) P).2

end
end SlabHeat3D
