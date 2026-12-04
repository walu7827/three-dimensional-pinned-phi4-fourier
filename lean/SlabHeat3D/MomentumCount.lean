import SlabHeat3D.PointSlots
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

def momentumFlag : J → ℕ := Sum.elim (fun _ => 0) (fun _ => 1)
def momentumCount (t : Fin d → J) : ℕ := ∑ r,momentumFlag (t r)
def PositionOnly (a : SlotArray J d) : Prop := ∀ t,momentumCount t≠0 → a t=0
def positionPart (a : SlotArray J d) (t : Fin d → J) :=
  if momentumCount t=0 then a t else 0

theorem momentum_count_perm (p : Equiv.Perm (Fin d)) (t : Fin d → J) :
    momentumCount (slotPerm p t)=momentumCount t :=
  Equiv.sum_comp p (fun r => momentumFlag (t r))

theorem momentum_count_cons (i : X) (t : Fin d → J) :
    momentumCount (slotCons (.inr i) t)=momentumCount t+1 := by
  unfold momentumCount
  rw [Fin.sum_univ_succ]
  simp [slotCons,momentumFlag,add_comm]

theorem position_part_only (a : SlotArray J d) : PositionOnly (positionPart a) :=
  fun _ h => if_neg h

theorem position_part_symmetric {a : SlotArray J d} (ha : SlotSymmetric a) :
    SlotSymmetric (positionPart a) := by
  intro p t
  simp only [positionPart,momentum_count_perm,ha p]

theorem position_slice_zero {a : SlotArray J (d+1)} (ha : PositionOnly a) (i : X) :
    (fun t => a (slotCons (.inr i) t))=0 := by
  funext t
  exact ha _ (by rw [momentum_count_cons]; omega)

theorem position_only_of_head {a : SlotArray J (d+1)} (ha : SlotSymmetric a)
    (h : ∀ i : X, ∀ t,a (slotCons (.inr i) t)=0) : PositionOnly a := by
  intro t ht
  obtain ⟨r,_,hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
  cases w : t r with
  | inl i => simp [w,momentumFlag] at hr
  | inr i =>
    let p := Equiv.swap (0 : Fin (d+1)) r
    have e : slotPerm p t 0=.inr i := by
      change t (p 0)=_
      simp [p,w]
    have k : slotPerm p t=slotCons (.inr i) (slotTail (slotPerm p t)) := by
      rw [←e]
      exact (Fin.cons_self_tail _).symm
    rw [←ha p,k,h]


end
end SlabHeat3D
