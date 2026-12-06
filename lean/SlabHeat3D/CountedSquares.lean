import SlabHeat3D.MomentumCount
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

def countSquare (w : ℕ → ℝ) (a : SlotArray J d) := ∑ t,w (momentumCount t)*(a t)^2

theorem count_square_one (a : SlotArray J d) : countSquare (fun _ => 1) a=slotSq a := by
  simp [countSquare,slotSq]

theorem counted_head_sum (g : SlotArray J (d+1)) (hg : SlotSymmetric g) :
    (∑ t,(momentumCount t:ℝ)*g t)=
      ((d:ℝ)+1)*(∑ i : X,∑ t,g (slotCons (.inr i) t)) := by
  have e (r : Fin (d+1)) :
      (∑ t,(momentumFlag (t r):ℝ)*g t)=∑ i : X,∑ t,g (slotCons (.inr i) t) := by
    let p := Equiv.swap r 0
    rw [←Equiv.sum_comp (slotPerm p) (fun t => (momentumFlag (t r):ℝ)*g t)]
    simp_rw [hg p,show ∀ t : Fin (d+1) → J,slotPerm p t r=t 0 from fun t => by
      change t (p r)=_
      simp [p] ]
    rw [slot_sum_head,Fintype.sum_sum_type]
    simp [momentumFlag]
  simp only [momentumCount,Nat.cast_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [e]
  simp

def stripWeight (w : ℕ → ℝ) (k : ℕ) := w (k+1)/((k:ℝ)+1)

theorem count_square_split (w : ℕ → ℝ) {a : SlotArray J (d+1)} (ha : SlotSymmetric a) :
    countSquare w a=w 0*slotSq (positionPart a)+
      ((d:ℝ)+1)*∑ i : X,countSquare (stripWeight w) (fun t => a (slotCons (.inr i) t)) := by
  let g := fun t => w (momentumCount t)/(momentumCount t:ℝ)*(a t)^2
  have hg : SlotSymmetric g := by
    intro p t
    simp only [g,momentum_count_perm,ha p]
  have e := counted_head_sum g hg
  have c (i : X) (t : Fin d → J) :
      g (slotCons (.inr i) t)=stripWeight w (momentumCount t)*(a (slotCons (.inr i) t))^2 := by
    simp [g,momentum_count_cons,stripWeight]
  simp_rw [c] at e
  unfold countSquare slotSq
  rw [←e,Finset.mul_sum,←Finset.sum_add_distrib]
  apply sum_congr rfl
  intro t _
  by_cases z : momentumCount t=0
  · simp [g,positionPart,z]
  · have u : (momentumCount t:ℝ)≠0 := by exact_mod_cast z
    simp only [positionPart,if_neg z,g]
    field_simp
    ring


end
end SlabHeat3D
