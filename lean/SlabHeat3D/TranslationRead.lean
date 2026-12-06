import SlabHeat3D.EndpointResidual
import SlabHeat3D.PacketApproximation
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

/-- The two branch values carried by the actual finite approximation
of the smooth mirror-odd test in R13 (113). -/
def translationValue (H : ScalarPolynomialData) (x : PacketPoint) (s : Bool) :=
  branchAmplitude (oddSymbol (scalarPolynomial H.terms)) x s

theorem translation_bound (H : ScalarPolynomialData) :
    ∃ C : ℝ,0≤C ∧ ∀ n M : ℕ,∀ [NeZero M],∀ v : SlabCoord (Site n M) → ℂ,
      cLength (fun i => ∑ j,oddTranslation H i j*v j)≤C*cLength v :=
  slab_quantize_bound (branchPolynomial (oddPolynomial H.terms))

private theorem translation_polar (H : ScalarPolynomialData) (x : PacketPoint)
    (u : N → ℂ) (q : PacketIndex n M × WaveCircle) :
    symbolPacket u q (slabSymbol (branchPolynomial (oddPolynomial H.terms)) x)=
      translationValue H x q.1.2.2 • slabPacket u q := by
  rw [odd_translation_symbol]
  funext i
  simp only [symbolPacket,spatialLift,branchMatrix,polar_symbol_action,
    Pi.smul_apply,smul_eq_mul,slabPacket,translationValue]
  ring

theorem translation_frame_read (H : ScalarPolynomialData) (g : 𝓢(ℝ,ℂ))
    (hg : (∫ x,‖g x‖^2)=1) {X : ℝ} (hx : X ∈ Set.Ioo (0:ℝ) 1)
    {a : ∀ n,Fin (n+1)} (ha : Tendsto (fun n : ℕ => ((a n).val:ℝ)/n) atTop (𝓝 X))
    {m : ℕ → ℕ} [∀ n,NeZero (m n)] {p : ∀ n,Face (m n)} {y z : WaveCircle}
    (hy : Tendsto (fun n => gridAngle (p n).1) atTop (𝓝 y))
    (hz : Tendsto (fun n => gridAngle (p n).2) atTop (𝓝 z)) (s : Bool) (k : WaveCircle) :
    Tendsto (fun n => cLength (packetResidual (oddTranslation H)
      (translationValue H (X,k,y,z) s) (slabPacket (wrappedWindow g n) ((a n,p n,s),k))))
      atTop (𝓝 0) := by
  have h := polynomial_packet_limit g hg hx ha hy hz s k (branchPolynomial (oddPolynomial H.terms))
  simp_rw [translation_polar] at h
  exact h

end
end SlabHeat3D
