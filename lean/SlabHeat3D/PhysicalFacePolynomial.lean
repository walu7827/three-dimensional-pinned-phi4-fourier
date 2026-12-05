import SlabHeat3D.PhysicalFacePropagation
import SlabHeat3D.FrameEnvelope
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
/-- R6 (51), the inner size limit at every fixed matrix polynomial.
The auxiliary frame envelope and the (50) input are both discharged. -/
theorem physical_face_polynomial_limit (hm : Tendsto m atTop atTop) (l q : ℝ)
    {ι : Type*} [Fintype ι] (P : ι → SlabMode) :
    Integrable (matrixEnergyDensity (faceSymbolDifference (faceImpactSymbol ν ℓ l q) P)) frameLaw ∧
    Tendsto (fun n => normalizedHSSq
      (fun a b => faceHessian (U n) (l*ε n^2/q) a b-slabQuantize P a b))
      atTop (𝓝 (matrixSymbolEnergy (faceSymbolDifference (faceImpactSymbol ν ℓ l q) P))) := by
  obtain ⟨g,hg,hg1⟩ := frame_envelope_exists
  exact face_polynomial_hs_limit g hg1 hm
    (Eventually.of_forall fun n => face_hessian_bound hν unitSpring (he n) (hs n) _)
    (physical_face_propagation hν he hs scale g hg hg1 l q) P

end
end SlabHeat3D
