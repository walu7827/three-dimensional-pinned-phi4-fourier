import SlabHeat3D.FirstLabelRise
namespace SlabHeat3D
open Finset MeasureTheory Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Topology NNReal ComplexConjugate
open Filter
open scoped Matrix
variable {n M k : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
local notation "Site₀" => Site n M
local notation "Quad" => J → J → ℂ

/-- In energy coordinates this is the row (Y E(t))ᵢ of R14 §1. -/
def flowedMomentumRow (V : Mat) (H : Quad) (t : ℝ) (i : Site₀) (b : J) :=
  ∑ a,(coefficientEntry V t b a:ℂ)*H (.inr i) a

theorem propagate_momentum_row (V : Mat) (H : Quad) (t : ℝ) (i : Site₀) (v : Fin 1 → J) :
    propagateSlots V t (momentumRow H i) v=flowedMomentumRow V H t i (v 0) := by
  rw [propagateSlots,←Equiv.sum_comp (Equiv.funUnique (Fin 1) J).symm]
  simp [momentumRow,tensorEntry,flowedMomentumRow]

/-- Keep all four labels even when three rows coincide. -/
def fourLabelRows (V : Mat) (H : Quad) (t : ℝ) (i : Site₀) : Fin 4 → J → ℂ :=
  let a := fun b => (oneCoefficientFlow V t (energyPositionRow V⁻¹ i) b:ℂ)
  ![a,a,a,flowedMomentumRow V H t i]

def rowTensor {X : Type*} (f : Fin k → X → ℂ) : ComplexSlots X k := fun v => ∏ r,f r (v r)

theorem propagate_four_rows (V : Mat) (H : Quad) (t : ℝ) (i : Site₀) :
    propagateSlots V t (attachThree (energyPositionRow V⁻¹ i) (momentumRow H i))=
      rowTensor (fourLabelRows V H t i) := by
  rw [propagate_three]
  funext v
  simp [rowTensor,Fin.prod_univ_succ,fourLabelRows,attachThree,attachLeg,slotTail,
    propagate_momentum_row]

theorem slice_row_tensor {X : Type*} (f : Fin (k+1) → X → ℂ) (x : X) (d : Fin (k+1)) :
    labelSlice (rowTensor f) x d=f d x • rowTensor (fun r : Fin k => f (Equiv.swap 0 d r.succ)) := by
  funext v
  rw [labelSlice,rowTensor,←Equiv.prod_comp (Equiv.swap 0 d),Fin.prod_univ_succ]
  simp [slotPerm,slotCons,rowTensor]

end
end SlabHeat3D
