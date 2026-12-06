import SlabHeat3D.MarkedSlots
import SlabHeat3D.EnergySlots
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

theorem slot_weight_momentum (U : Matrix I I ℝ) (i : I) (t : Fin d → J) (x : Ph) :
    momentumD i (fun y => slotWeight (energyChart U y) t) x=
      ∑ r, markedWeight (energyChart U x) (fun a => if a=Sum.inr i then 1 else 0) r t := by
  let l := fun r => energyLeg U (t r)
  change fderiv ℝ (fun y => ∏ r, l r y) x (momentumDirection i)=_
  rw [fderiv_finset_prod (g:=fun r => ⇑(l r)) (fun r _ => (l r).differentiableAt),
    ContinuousLinearMap.sum_apply]
  refine sum_congr rfl (fun r _ => ?_)
  rw [marked_weight_erase,(l r).fderiv,ContinuousLinearMap.smul_apply,smul_eq_mul,mul_comm]
  dsimp only [l]
  rw [energy_leg_momentum]
  rfl

theorem slots_momentum_marked (U : Matrix I I ℝ) (a : SlotArray J d) (i : I) (x : Ph) :
    momentumD i (energySlots U a) x=
      ∑ r, slotPair a (markedWeight (energyChart U x) (fun b => if b=Sum.inr i then 1 else 0) r) := by
  have e : momentumD i (energySlots U a) x=
      ∑ t, a t*momentumD i (fun y => slotWeight (energyChart U y) t) x :=
    trial_sum_direction univ a (fun t => (energy_weight_degree U t).temperate) x _
  rw [e]
  simp_rw [slot_weight_momentum,Finset.mul_sum]
  exact Finset.sum_comm

theorem marked_momentum_column (a : SlotArray J (d+1)) (y : J → ℝ) (i : I) :
    slotPair a (markedWeight y (fun b => if b=Sum.inr i then 1 else 0) 0)=
      ∑ t, a (slotCons (.inr i) t)*slotWeight y t := by
  unfold slotPair
  rw [slot_sum_tail]
  simp [marked_weight_cons,ite_mul,mul_ite]

theorem symmetric_slots_momentum (U : Matrix I I ℝ) {a : SlotArray J (d+1)}
    (h : SlotSymmetric a) (i : I) (x : Ph) :
    momentumD i (energySlots U a) x=
      ((d:ℝ)+1)*(∑ t, a (slotCons (.inr i) t)*slotWeight (energyChart U x) t) := by
  rw [slots_momentum_marked]
  have e (r : Fin (d+1)) :
      slotPair a (markedWeight (energyChart U x) (fun b => if b=Sum.inr i then 1 else 0) r)=
      ∑ t, a (slotCons (.inr i) t)*slotWeight (energyChart U x) t :=
    (marked_pair_head h _ _ r).trans (marked_momentum_column a _ i)
  simp_rw [e]
  simp


end
end SlabHeat3D
