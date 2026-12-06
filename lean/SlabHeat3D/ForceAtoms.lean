import SlabHeat3D.ForceGraphs
import SlabHeat3D.LabelledPosition
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory
open scoped Matrix ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {n M k : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "Root" => Matrix S S ℝ
local notation "TG" => Function.HasTemperateGrowth
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

def WickDiagram.atom (Y : WickDiagram n M (Fin k) V E) (W : Root) (f : V → S) :=
  rowWick (referenceGibbs W) (fun j => Y.row j (f (Y.r j)))
    ((∏ v,Y.weight v (f v))*(∏ e,Y.matrix e (f (Y.a e)) (f (Y.d e))))

variable (Y : WickDiagram n M (Fin k) V E) (X : WickDiagram n M (Fin (k+1)) V E)

omit [DecidableEq V] in
theorem atom_growth (W : Root) (f : V → S) : TG (Y.atom W f) := row_growth _ _ _

theorem atom_sum (W : Root) : Y.test W=fun x => ∑ f,Y.atom W f x := by
  funext x
  simp only [WickDiagram.test,energyAppellTensor,WickDiagram.tensor,mul_sum,
    WickDiagram.atom,rowWick]
  rw [sum_comm]

omit [DecidableEq V] in
theorem atom_position (v : V) (f : V → S) :
    wickA U (f v) (Y.atom U f)=(Y.position v).atom U f := by
  unfold WickDiagram.atom
  rw [row_position hν he hs]
  congr 1
  funext j
  cases j using Fin.cases <;> simp [WickDiagram.position,slotCons]

omit [DecidableEq V] in
theorem atom_link (v : V) (f : V → S) :
    wickD (harmonicVector U (siteLeg (f v))) (X.atom U f)=
      fun x => ∑ r,(X.link r v U).atom U f x := by
  letI := harmonic_probability (n:=n) (M:=M) hν zero_le_one he hs
  unfold WickDiagram.atom
  rw [row_direction]
  funext x
  apply sum_congr rfl
  intro r _
  simp only [WickDiagram.link,Fintype.prod_option,Option.elim,Function.comp_apply]
  rw [mul_assoc,mul_comm (∏ e,X.matrix e _ _)]
  rfl

omit [DecidableEq V] in
theorem atom_force (l : S) (f : V → S) :
    wickD (momentumDirection l) (X.atom U f)=fun x =>
      ∑ r,(X.attachForce r).atom U (fun u => u.elim l f) x := by
  letI := harmonic_probability (n:=n) (M:=M) hν zero_le_one he hs
  unfold WickDiagram.atom
  rw [row_direction]
  funext x
  apply sum_congr rfl
  intro r _
  simp [WickDiagram.attachForce,Fintype.prod_option,energy_leg_momentum,apply_ite Complex.ofReal,mul_ite]
  rw [mul_assoc,mul_comm (∏ e,X.matrix e _ _)]
  rfl

end
end SlabHeat3D.EulerSum
