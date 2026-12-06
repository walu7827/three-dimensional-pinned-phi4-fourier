import SlabHeat3D.Return42Board
import SlabHeat3D.CombinedRead
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
open PacketTopology ProbabilityTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Root" => Matrix S S ℝ
local notation "Quad" => J → J → ℂ
set_option synthInstance.maxSize 8192
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs
local notation "C₀" => hartreeProfile n M hν zero_le_one he hs

/-- The only input left in (119) after (122). Both its fourth and
sixth outputs are retained, with its second projection removed. -/
def fromFourth (V : Root) (c : Field n M) (A : Quad) (T ξ : ℝ) :=
  returnClock V c T ξ (fourthInput V A)-
    fourthWick V (integratedHessian (Ioc 0 T) (fourthOutput V A) ξ)

theorem high_return_remove42 {A : Quad} (sym : ∀ i j,A i j=A j i) (T ξ : ℝ) :
    highReturn U C₀ A T ξ=fromFourth U C₀ A T ξ+
      fourthInput U (returnHessian U (returnInputMatrix U (forceDiagonal U (fourthWick U A))) T ξ) := by
  have a : duhamelForce U C₀ T ξ (fourthWick U A)=returnClock U C₀ T ξ (fourthInput U A)+
      returnClock U C₀ T ξ (fourthWick U (returnInputMatrix U (forceDiagonal U (fourthWick U A)))) :=
    (return_separation hν he hs sym T ξ).2.2.1
  rw [highReturn,a,fullReturnHessian,fourth_wick_add,fromFourth,←clock42_split hν he hs]
  abel

/-- Exact substitution into the original scalar. No projected term
from the fourth input is estimated or discarded in this equality. -/
theorem projected_remove42 {A : Quad} (sym : ∀ i j,A i j=A j i)
    (hn : 0<n) {T : ℝ} (ht : 0≤T) (ξ : ℝ) :
    projectedSourceRead U C₀ ν ε T ξ A-sourceRead ν 1 ε T ξ (fromFourth U C₀ A T ξ)=
      read42 U ν ε T ξ (forceDiagonal U (fourthWick U A)) := by
  have a : fromFourth U C₀ A T ξ ∈ phasePolys n M 6 :=
    Submodule.sub_mem _ (fourth_input_average hν he hs A T ξ).1
      (fourth_output_average hν he hs A T ξ).1
  have b := phase_polys_mono (show 4≤6 by decide) (fourth_input_poly hν he hs
    (returnHessian U (returnInputMatrix U (forceDiagonal U (fourthWick U A))) T ξ))
  rw [projectedSourceRead,high_return_remove42 hν he hs sym,
    (oscillatory_reads hν he hn ht ξ).add a b,add_sub_cancel_left,
    read42_clock hν he hs hn ht,clock42_split hν he hs]

end
end SlabHeat3D.EulerSum
