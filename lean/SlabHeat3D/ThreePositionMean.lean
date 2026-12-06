import SlabHeat3D.ThreeLegTail
import SlabHeat3D.MeanLayer
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {n M k : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Root" => Matrix S S ℝ
variable {ν ε : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs
local notation "H" => referenceGibbs U


variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
  (X : WickDiagram n M (Fin (k+3)) V E) (v : V)

/-- The three designated slots are the unshifted physical positions.
All other rows and all internal graph matrices remain unrestricted
apart from the original diagram hypotheses. -/
def WickDiagram.threePositions : Prop :=
  X.threeAt v ∧ ∀ l,
    X.row 0 l=(1 : Matrix J J ℂ) (.inl l) ∧
    X.row (Fin.succ 0) l=(1 : Matrix J J ℂ) (.inl l) ∧
    X.row (Fin.succ (Fin.succ 0)) l=(1 : Matrix J J ℂ) (.inl l)

theorem three_position_tensor (D : Root) (h : X.threePositions v) :
    (X.right (complexChart D⁻¹)).tensor=
      newTriple D ((X.right (complexChart D⁻¹)).afterThree.baseTensor v) := by
  have a (l : S) (j : J) :
      ((1 : Matrix J J ℂ) (.inl l) ᵥ* complexChart D⁻¹) j=
        (energyPositionRow D⁻¹ l j:ℂ) := by
    change ((1 : Matrix J J ℂ)*complexChart D⁻¹) (.inl l) j=_
    rw [one_mul]
    cases j <;> rfl
  funext b
  rw [three_factor (X.right (complexChart D⁻¹)) v h.1,newTriple,sum_apply]
  apply sum_congr rfl
  intro l _
  obtain ⟨p,q,r⟩ := (h.2 l)
  simp only [WickDiagram.firstThree,WickDiagram.right,p,q,r,a,attachThree,attachLeg,slotTail,mul_assoc]
  rfl

def positionCost (V E : Type*) [Fintype V] [Fintype E] (k : ℕ) (ν L D : ℝ) :=
  ((k+3).factorial:ℝ)*(12*(D*(1/ν^2)^2))*
    tailCost V E k (max L (L*(1+1/ν)+L*(1+1/ν)))

theorem three_position_mean {D L R : ℝ} (hR : 0<R) (hd : 0≤D)
    (decay : ∀ t ∈ Icc (0:ℝ) R,positionMaximum U U⁻¹ t≤D*(1+t)^(-((7:ℝ)/6)))
    (h : X.threePositions v) (ok : X.admissible) (bd : X.Bounded L) :
    slabPower H (harmonicMean U R (X.test U))≤positionCost V E k ν L D/R := by
  have p : 0≤1+1/ν := by positivity
  have b : ‖energyOp (complexChart U⁻¹)‖≤1+1/ν :=
    energy_op_bound _ p fun z => coeff_of_square p
      (array_bound_complex (inverse_chart_bound hν zero_le_one he hs) z)
  rw [diagram_inverse_chart hν he hs,three_position_tensor X v U h]
  exact triple_mean_power hν he hs hR hd decay _
    (three_tail_mass (X.right (complexChart U⁻¹)) v h.1 ok (bd.right b))

end
end SlabHeat3D.EulerSum
