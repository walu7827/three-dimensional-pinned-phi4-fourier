import SlabHeat3D.PhysicalFaceLimit
import SlabHeat3D.CircleImpact
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Real Topology NNReal ENNReal ComplexConjugate SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "I" => Complex.I

open PacketTopology
variable {ν ℓ : ℝ} (hν : 0<ν) {m : ℕ → ℕ} [∀ n,NeZero (m n)]
    {ε : ℕ → ℝ} (he : ∀ n,0≤ε n) (hs : ∀ n,3*ε n<ν^4)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "unitSpring" => (by norm_num : (0:ℝ)≤1)
local notation "U" => (fun n => hartreeEnergyRoot n (m n) hν unitSpring (he n) (hs n))
include scale

/-- Supply the previously open (50) input to the frame calculation
with the original face Hessian and the two polarizations of (45). -/
theorem physical_face_propagation (g : 𝓢(ℝ,ℂ)) (hg : HasCompactSupport (fun u : ℝ => (𝓕 g) u))
    (hg1 : (∫ u,‖g u‖^2)=1) (l q : ℝ) :
    FacePacketPropagation g (fun n => faceHessian (U n) (l*ε n^2/q)) (faceImpactSymbol ν ℓ l q) := by
  intro X hx k hk y z b p hb hy hz s
  rw [face_impact_symbol_ray _ _ _ _ _ hk]
  have e (n : ℕ) :
      initialSlabPacket g (b n) (p n) s k=
        flightInput (slabFlight (n:=n) hν (he n) (hs n) (p n) s k (b n).val g) (p n) := by
    simp only [initialSlabPacket,flightInput,slabFlight,Complex.ofReal_natCast]
  simp_rw [e]
  exact physical_face_packet_limit hν he hs scale p hy hz g hg s hk hx hb hg1 l q

end
end SlabHeat3D
