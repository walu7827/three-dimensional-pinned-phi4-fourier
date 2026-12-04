import SlabHeat3D.SlotEvaluation
import SlabHeat3D.SlotMomentum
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

theorem energy_insert_exact (U A : Matrix I I ℝ) (h : A*U=1)
    (a : SlotArray J (d+1)) :
    energySlots U (slotRaise A a)=fun x => -quarticAscent (energySlots U a) x := by
  funext x
  have e := energy_slots_sym U a
  change slotEval (slotRaise A a) (energyChart U x)=_
  rw [slot_raise_eval,slot_insert_eval,←e]
  unfold quarticAscent
  simp_rw [energy_position_read U A h,symmetric_slots_momentum U (slot_sym_symmetric a)]
  rw [neg_mul,Finset.mul_sum]
  congr 1
  exact sum_congr rfl (fun i _ => by ring)

theorem energy_generator_slots (ν g ε : ℝ) (U A : Matrix I I ℝ) (h : A*U=1)
    (a : SlotArray J (d+1)) (x : Ph) :
    generator ν g ε 0 (energySlots U a) x=
      generator ν g 0 0 (energySlots U a) x+ε*energySlots U (slotRaise A a) x := by
  rw [physical_generator_quartic_split,energy_insert_exact U A h]
  ring


end
end SlabHeat3D
