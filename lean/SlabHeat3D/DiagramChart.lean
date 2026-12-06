import SlabHeat3D.DiagramRows
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory
open scoped Matrix ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Root" => Matrix S S ℝ
local notation "Ph" => Phase n M

variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs
local notation "H" => referenceGibbs U

variable {k : ℕ} {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
  (X : WickDiagram n M (Fin k) V E)

/-- Read a diagram in physical coordinates, with the Wick subtraction
taken in the Hartree law throughout. -/
def WickDiagram.test (W : Root) :=
  energyAppellTensor 1 (referenceGibbs W) X.tensor

theorem diagram_chart :
    energyAppellTensor U H X.tensor=(X.right (complexChart U)).test U := by
  have ch (a : Fin k → J) (x : Ph) :
      energyAppell U H a x=∑ b,tensorEntry (chartEntry U) a b*energyAppell 1 H b x := by
    have t := energy_appell_change hν zero_le_one he hs
      (show (0:ℝ) ∈ Set.Icc 0 1 from ⟨le_rfl,zero_le_one⟩) U a x
    rw [static_law_harmonic] at t
    exact t
  funext x
  simp only [WickDiagram.test,energyAppellTensor,ch,WickDiagram.right_tensor,
    Complex.ofReal_sum,Complex.ofReal_mul,tensorEntry,Complex.ofReal_prod,complexChart,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  ring

theorem diagram_inverse_chart :
    X.test U=energyAppellTensor U H (X.right (complexChart U⁻¹)).tensor := by
  rw [diagram_chart hν he hs,WickDiagram.right_mul,
    short_chart_cancel _ _ (physical_energy_root_inverse hν zero_le_one he hs).1,
    WickDiagram.right_one]

/-- The coefficient evolution is transposed when applied to rows. -/
theorem diagram_evolution_tensor (W : Root) (t : ℝ) :
    propagateSlots W t X.tensor=(X.right (evolutionMatrix W t)).tensor := by
  funext a
  rw [WickDiagram.right_tensor]
  simp only [propagateSlots,evolutionMatrix,tensorEntry,Complex.ofReal_prod]

end
end SlabHeat3D.EulerSum
