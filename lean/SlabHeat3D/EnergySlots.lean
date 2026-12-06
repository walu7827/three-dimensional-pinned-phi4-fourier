import SlabHeat3D.SlotSymmetry
import SlabHeat3D.ProjectedLegs
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
open scoped Matrix
variable {n M d : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "Ph" => Phase n M
local notation "Pol" => ParityPolynomial (Phase n M)

def energyLeg (U : Matrix I I ℝ) (a : J) : Ph →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => energyChart U x a
    map_add' := by intro x y; cases a <;> simp [energyChart,mulVec_add]
    map_smul' := by intro c x; cases a <;> simp [energyChart,mulVec_smul]
  }

theorem energy_leg_momentum (U : Matrix I I ℝ) (i : I) (a : J) :
    energyLeg U a (momentumDirection i)=(if a=Sum.inr i then 1 else 0) := by
  change energyChart U (momentumDirection i) a=_
  cases a <;> simp [energyChart,momentumDirection,Pi.single_apply,eq_comm]

def energySlots (U : Matrix I I ℝ) (a : SlotArray J d) (x : Ph) :=
  slotEval a (energyChart U x)

theorem energy_weight_degree (U : Matrix I I ℝ) (t : Fin d → J) :
    Pol d (fun x => slotWeight (energyChart U x) t) := by
  have h := leg_product_degree univ (fun i => energyLeg U (t i))
  rw [card_univ,Fintype.card_fin] at h
  exact h

theorem energy_slots_degree (U : Matrix I I ℝ) (a : SlotArray J d) :
    Pol d (energySlots U a) :=
  ParityPolynomial.finset_sum univ (fun t _ => (energy_weight_degree U t).scale (a t))

theorem energy_slots_sym (U : Matrix I I ℝ) (a : SlotArray J d) :
    energySlots U (slotSym a)=energySlots U a :=
  funext fun _ => slot_eval_sym _ _


end
end SlabHeat3D
