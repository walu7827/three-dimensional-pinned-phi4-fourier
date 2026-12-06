import SlabHeat3D.DiagramChart
import SlabHeat3D.DiagramColumnBound
import SlabHeat3D.ConditionalWick
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory
open scoped Matrix ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M

variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs

variable {k : ℕ} {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
  (X : WickDiagram n M (Fin k) V E)

theorem diagram_path_integrable {t : ℝ} (ht : 0≤t) (x : Ph) :
    Integrable (fun w => X.test U (referencePath U (x,w) t)) (bathLaw M) := by
  rw [diagram_inverse_chart hν he hs X]
  exact harmonic_wick_integrable hν zero_le_one he hs ht _ x

/-- R14 (120). For the actual reference bath average, every open
physical row is right-multiplied by E(t) at once, at any degree. -/
theorem diagram_transition {t : ℝ} (ht : 0≤t) :
    harmonicTransition U t (X.test U)=(X.right (physicalEvolution U t)).test U := by
  rw [diagram_inverse_chart hν he hs X,harmonic_wick_transition hν zero_le_one he hs ht,
    diagram_evolution_tensor,diagram_chart hν he hs,WickDiagram.right_mul,
    WickDiagram.right_mul,physical_evolution_chart]

end
end SlabHeat3D.EulerSum
