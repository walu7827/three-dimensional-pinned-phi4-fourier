import SlabHeat3D.FaceQuadraticInput
import SlabHeat3D.BulkQuadraticInput
import SlabHeat3D.MacroDensityConclusion
namespace SlabHeat3D
open Finset MeasureTheory Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Topology NNReal ComplexConjugate
open Filter
open scoped Matrix
variable {n M : ℕ} [NeZero M] {ν : ℝ}
    (hν : 0<ν) (hn : 0<n)
local notation "J" => SlabCoord (Site n M)
local notation "Quad" => J → J → ℂ

/-- Frequency weight and upper support of its time kernel in (181). -/
structure InputClock (B L : ℝ) where
  b : ℝ → ℂ
  ib : Integrable b
  mass : (∫ η,‖b η‖)≤L
  kernel : ∀ t,B≤t → (∫ η : ℝ,portPhase η t*b η)=0

structure InputBoard (ν A H : ℝ) (n M : ℕ) where
  aspect : (n:ℝ)≤A*M
  ε : ℝ
  he : 0≤ε
  scale : ε*Real.sqrt n≤H
  hs : 3*ε<ν^4

variable {A B H L G : ℝ} (x : InputBoard ν A H n M) (c : InputClock B L)
local notation "W" => hartreeEnergyRoot n M hν (by norm_num : (0:ℝ)≤1) x.he x.hs

def faceDensityInput :
    DensityInput ν B A H L ((1/2)/2) n :=
  @DensityInput.mk _ _ _ _ _ _ _ M inferInstance x.aspect x.ε x.he x.scale x.hs
    c.b c.ib c.mass c.kernel (Ioi 0) (fun t => halfSlots (faceTimeHessian W t))
    measurableSet_Ioi (fun _ h => le_of_lt h)
    (half_input_integrable (face_time_integrable (n:=n) (M:=M) hν (by norm_num : (0:ℝ)≤1) x.he x.hs))
    (half_input_operator (Ioi 0) (faceTimeHessian W) (by norm_num : (0:ℝ)≤1/2) (fun ξ => by
      rw [integrated_face]; exact face_hessian_bound hν (by norm_num : (0:ℝ)≤1) x.he x.hs ξ))

def bulkDensityInput (hn : 0<n) (hb : 0≤B) (F : Quad) (gp : 0≤G)
    (op : PairBound F G) : DensityInput ν B A H L (B*G/2) n :=
  @DensityInput.mk _ _ _ _ _ _ _ M inferInstance x.aspect x.ε x.he x.scale x.hs
    c.b c.ib c.mass c.kernel (Ioc 0 (B*n)) (fun t => halfSlots (bulkTimeHessian W F t))
    measurableSet_Ioc (fun _ h => h.1.le)
    (half_input_integrable (bulk_time_integrable W F B))
    (half_input_operator (Ioc 0 (B*n)) (bulkTimeHessian W F) (mul_nonneg hb gp)
      (bulk_hessian_bound hν (by norm_num : (0:ℝ)≤1)
      x.he hn x.hs hb gp op))

end
end SlabHeat3D
