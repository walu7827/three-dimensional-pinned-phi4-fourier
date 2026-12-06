import SlabHeat3D.EnergyDecoding
import SlabHeat3D.SlotSizes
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

def momentumHead (i : I) (a : SlotArray J d) (t : Fin (d+1) → J) :=
  (if t 0=Sum.inr i then (1:ℝ) else 0)*a (slotTail t)

def momentumSlice (i : I) (b : SlotArray J (d+1)) (t : Fin d → J) := b (slotCons (.inr i) t)

theorem momentum_head_energy (U : Matrix I I ℝ) (i : I) (a : SlotArray J d) (x : Ph) :
    energySlots U (momentumHead i a) x=energySlots U a x*x.2 i := by
  have q := slot_eval_prepend (fun z : J => if z=Sum.inr i then (1:ℝ) else 0) a (energyChart U x)
  refine q.trans ?_
  simp [energySlots,energyChart,mul_comm]

theorem momentum_head_metric (V : ℝ) (i : I) (a : SlotArray J d) (b : SlotArray J (d+1)) :
    slotMetric V (momentumHead i a) b=((d:ℝ)+1)*slotMetric V a (momentumSlice i b) := by
  have e : slotPair (momentumHead i a) b=slotPair a (momentumSlice i b) := by
    unfold slotPair
    rw [slot_sum_tail]
    simp [momentumHead,momentumSlice,ite_mul]
  rw [slotMetric,slotMetric,e,Nat.factorial_succ]
  push_cast
  ring

theorem momentum_slice_energy (U : Matrix I I ℝ) (i : I) {b : SlotArray J (d+1)}
    (hb : SlotSymmetric b) (x : Ph) :
    momentumD i (energySlots U b) x=((d:ℝ)+1)*energySlots U (momentumSlice i b) x :=
  symmetric_slots_momentum U hb i x


end
end SlabHeat3D
