import SlabHeat3D.WickCovarianceBound
import SlabHeat3D.ShortNativeBoard
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory
open scoped Matrix ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Sq" => Matrix J J ℂ

variable {α V E : Type*} (X : WickDiagram n M α V E)

/-- Only open rows evolve in R14 (120). All internal edges and
diagonal weights retain their original summation indices. -/
def WickDiagram.right (T : Sq) : WickDiagram n M α V E :=
  { X with row := fun i x => X.row i x ᵥ* T }

theorem WickDiagram.right_one : X.right 1=X := by
  simp [right]

theorem WickDiagram.right_mul (T R : Sq) :
    (X.right T).right R=X.right (T*R) := by
  simp [right,Matrix.vecMul_vecMul]

variable [Fintype α] [DecidableEq α] [Fintype V] [DecidableEq V] [Fintype E]

/-- Expanding all open occurrences at once commutes with the original
vertex sum. The entry T(b,a) acts on the coefficient labelled b. -/
theorem WickDiagram.right_tensor (T : Sq) (a : α → J) :
    (X.right T).tensor a=∑ b : α → J,(∏ i,T (b i) (a i))*X.tensor b := by
  simp only [tensor,right,Matrix.vecMul,dotProduct,Fintype.prod_sum,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro f _
  rw [prod_mul_distrib]
  ring

end
end SlabHeat3D.EulerSum
