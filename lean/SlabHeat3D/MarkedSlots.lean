import SlabHeat3D.SlotSymmetry
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
variable {J : Type*} {d : ℕ}

def slotCons (a : J) (t : Fin d → J) : Fin (d+1) → J := Fin.cons a t
def slotTail (t : Fin (d+1) → J) : Fin d → J := fun i => t i.succ

@[simp] theorem slot_head_cons (a : J) (t : Fin d → J) : slotCons a t 0=a := Fin.cons_zero ..
@[simp] theorem slot_tail_cons (a : J) (t : Fin d → J) : slotTail (slotCons a t)=t :=
  by funext i; simp [slotTail,slotCons]

variable [Fintype J] in
theorem slot_sum_head (f : (Fin (d+1) → J) → ℝ) :
    (∑ t, f t)=∑ a, ∑ t, f (slotCons a t) := by
  rw [←Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (d+1) => J)) f,Fintype.sum_prod_type]
  rfl

variable [Fintype J] in
theorem slot_sum_tail (f : (Fin (d+1) → J) → ℝ) :
    (∑ t, f t)=∑ t, ∑ a, f (slotCons a t) := by
  rw [slot_sum_head,Finset.sum_comm]

theorem slot_weight_cons (y : J → ℝ) (a : J) (t : Fin d → J) :
    slotWeight y (slotCons a t)=y a*slotWeight y t := by
  unfold slotWeight
  rw [Fin.prod_univ_succ]
  simp [slotCons]

def markedWeight (y z : J → ℝ) (r : Fin d) (t : Fin d → J) :=
  ∏ i, if i=r then z (t i) else y (t i)

theorem marked_weight_erase (y z : J → ℝ) (r : Fin d) (t : Fin d → J) :
    markedWeight y z r t=z (t r)*(∏ i ∈ univ.erase r, y (t i)) := by
  unfold markedWeight
  rw [←mul_prod_erase _ _ (mem_univ r),if_pos rfl]
  congr 1
  exact prod_congr rfl fun i hi => if_neg (mem_erase.mp hi).1

theorem marked_weight_cons (y z : J → ℝ) (a : J) (t : Fin d → J) :
    markedWeight y z 0 (slotCons a t)=z a*slotWeight y t := by
  unfold markedWeight slotWeight
  rw [Fin.prod_univ_succ]
  simp [slotCons]

theorem marked_weight_perm (y z : J → ℝ) (p : Equiv.Perm (Fin d)) (r : Fin d) (t : Fin d → J) :
    markedWeight y z r (slotPerm p t)=markedWeight y z (p r) t := by
  unfold markedWeight
  rw [←Equiv.prod_comp p (fun i => if i=p r then z (t i) else y (t i))]
  simp only [Equiv.apply_eq_iff_eq]
  rfl

variable [Fintype J] in
theorem marked_pair_head {a : SlotArray J (d+1)} (h : SlotSymmetric a)
    (y z : J → ℝ) (r : Fin (d+1)) :
    slotPair a (markedWeight y z r)=slotPair a (markedWeight y z 0) := by
  let p := Equiv.swap r 0
  have e : p r=0 := Equiv.swap_apply_left ..
  unfold slotPair
  rw [←Equiv.sum_comp (slotPerm p) (fun t => a t*markedWeight y z r t)]
  simp_rw [show ∀ t, a (slotPerm p t)=a t from h p,marked_weight_perm,e]


end
end SlabHeat3D
