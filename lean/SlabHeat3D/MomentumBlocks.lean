import SlabHeat3D.CountedSquares
import SlabHeat3D.EnergySlice
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
variable {X : Type*} {d : ℕ}
local notation "J" => SlabCoord X

variable [Fintype X]
local notation "Arr" => SlotArray (SlabCoord X)

/-- Both the Gibbs defect and the first-order pair correction obey these
identities. The index k represents k+1 legs. -/
structure MomentumCompatible (D : ∀ k,Arr (k+1) → Arr (k+1)) : Prop where
  symm : ∀ k a, SlotSymmetric a → SlotSymmetric (D k a)
  exchange : ∀ k a b, SlotSymmetric a → SlotSymmetric b → slotPair a (D k b)=slotPair b (D k a)
  zero : ∀ k,D k 0=0
  base : ∀ a,SlotSymmetric a → ∀ i : X,∀ t,D 0 a (slotCons (.inr i) t)=0
  step : ∀ k a,SlotSymmetric a → ∀ i : X,∀ t,D (k+1) a (slotCons (.inr i) t)=
    D k (fun u => a (slotCons (.inr i) u)) t

variable {D : ∀ k,SlotArray (SlabCoord X) (k+1) → SlotArray (SlabCoord X) (k+1)}

theorem compatible_position_only (h : MomentumCompatible D) {a : Arr (d+1)}
    (ha : SlotSymmetric a) (pa : PositionOnly a) : PositionOnly (D d a) := by
  apply position_only_of_head (h.symm d a ha)
  cases d with
  | zero => exact h.base a ha
  | succ k =>
    intro i t
    rw [h.step k a ha,position_slice_zero pa,h.zero,Pi.zero_apply]

theorem position_pair_right {a : Arr d} (pa : PositionOnly a) (b : Arr d) :
    slotPair a (positionPart b)=slotPair a b := by
  apply sum_congr rfl
  intro t _
  by_cases z : momentumCount t=0
  · simp [positionPart,z]
  · rw [pa t z,zero_mul,zero_mul]

theorem position_pair_left {a : Arr d} (pa : PositionOnly a) (b : Arr d) :
    slotPair (positionPart b) a=slotPair b a := by
  rw [slot_pair_comm,position_pair_right pa,slot_pair_comm]

theorem position_part_commutes (h : MomentumCompatible D) {b : Arr (d+1)}
    (hb : SlotSymmetric b) : positionPart (D d b)=D d (positionPart b) := by
  let a := positionPart (D d b)-D d (positionPart b)
  have u := position_part_symmetric hb
  have v := compatible_position_only h u (position_part_only b)
  have s : SlotSymmetric a := by
    intro p t
    simp only [a,Pi.sub_apply,(position_part_symmetric (h.symm d b hb)) p,(h.symm d _ u) p]
  have p : PositionOnly a := by
    intro t z
    simp only [a,Pi.sub_apply,position_part_only _ t z,v t z,sub_self]
  have e : slotPair a (positionPart (D d b))=slotPair a (D d (positionPart b)) := by
    rw [position_pair_right p,h.exchange d a b s hb,h.exchange d a _ s u,
      position_pair_left (compatible_position_only h s p)]
  have z : (∑ t,(a t)^2)=0 := by
    have w : slotPair a a=0 := by
      have r : slotPair a a=slotPair a (positionPart (D d b))-slotPair a (D d (positionPart b)) := by
        simp only [slotPair,a,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
      rw [r,e,sub_self]
    simpa only [slotPair,sq] using w
  funext t
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg
    (fun _ _ => sq_nonneg _)).mp z t (mem_univ t)))


end
end SlabHeat3D
