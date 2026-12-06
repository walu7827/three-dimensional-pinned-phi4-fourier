import SlabHeat3D.BulkFrameComparison
import SlabHeat3D.EndpointBranches
import SlabHeat3D.FrameEnvelope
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
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
local notation "unitSpring" => (by norm_num : (0:ℝ)≤1)
local notation "U" => (fun n => hartreeEnergyRoot n (m n) hν unitSpring (he n) (hs n))

include scale

/-- R13 (113) for the fixed finite translation approximation to Q_n(g).
For every fixed comparison polynomial, the full normalized squared HS
error converges to the two-branch symbol error as in R6 (51). -/
theorem reflected_translation_hs (hm : Tendsto m atTop atTop)
    (H : ScalarPolynomialData) {B : ℝ} (hb : 0≤B) (η : ℝ)
    {ι : Type*} [Fintype ι] (P : ι → SlabMode) :
    let f := reflectedBulkSymbol ν B η (oddSymbol (scalarPolynomial H.terms))
    let D := fun x i j => branchMatrix f x i j-slabSymbol P x i j
    Integrable (matrixEnergyDensity D) frameLaw ∧
      Tendsto (fun n => normalizedHSSq (fun i j =>
        bulkHessian (U n) (oddTranslation H) B (η/n) i j-slabQuantize P i j))
        atTop (𝓝 (matrixSymbolEnergy D)) := by
  intro f D
  obtain ⟨g,hg,u⟩ := frame_envelope_exists
  obtain ⟨C,cp,c⟩ := translation_bound H
  apply bulk_frame_comparison g u hm (C := B*C) _ (branchAmplitude f) _ P
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact bulk_action_bound hν (he n) (hs n) cp (c n (m n)) hn hb η
  · filter_upwards [frame_grid_limit hm,frame_nongrazing] with q h v
    rcases q with ⟨w,X,y,z⟩
    obtain ⟨k,e,hk⟩ := v
    change (k:WaveCircle)=w at e
    subst w
    intro s
    unfold f
    simp only [framePoint,reflected_bulk_branch]
    exact endpoint_time_read hν he hs scale _ h.2.2.1 h.2.2.2 g hg u s hk h.1 h.2.1 H hb η

end
end SlabHeat3D
