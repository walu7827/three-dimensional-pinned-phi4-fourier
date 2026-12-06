import SlabHeat3D.PairLegOrbit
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

variable [Fintype X] [DecidableEq X]
local notation "row" => energyPositionRow

def twoCons (x y : J) (t : Fin d → J) := slotCons x (slotCons y t)

omit [DecidableEq X] in
theorem two_slot_sum (f : SlotArray J (d+2)) :
    (∑ u,f u)=∑ t,∑ y,∑ x,f (twoCons x y t) := by
  rw [slot_sum_tail,slot_sum_tail (f:=fun u => ∑ x,f (slotCons x u))]
  rfl

theorem head_pair_kernel (A : Matrix X X ℝ) (x y z w : J) (t u : Fin d → J) :
    pairLeg A 0 (Fin.succ 0) (twoCons x y t) (twoCons z w u)=
      if t=u then ∑ i,row A i x*row A i y*(row A i z*row A i w) else 0 := by
  have e : ((0 : Fin (d+2))≠Fin.succ 0 ∧
      ∀ k,k≠0 → k≠Fin.succ 0 → twoCons x y t k=twoCons z w u k) ↔ t=u := by
    constructor
    · rintro ⟨_,h⟩
      funext k
      simpa [twoCons,slotCons] using h k.succ.succ (Fin.succ_ne_zero _)
        (fun a => Fin.succ_ne_zero k (Fin.succ_injective _ a))
    · rintro rfl
      refine ⟨(Fin.succ_ne_zero _).symm,fun k => ?_⟩
      refine Fin.cases (by simp) (fun j => ?_) k
      refine Fin.cases (by simp) (fun l => ?_) j
      simp [twoCons,slotCons]
  unfold pairLeg
  simp only [e]
  simp [twoCons,slotCons]

omit [DecidableEq X] in
def pairRead (A : Matrix X X ℝ) (a : SlotArray J (d+2)) (t : Fin d → J) (i : X) :=
  ∑ y,∑ x,row A i x*row A i y*a (twoCons x y t)

theorem head_pair_apply (A : Matrix X X ℝ) (b : SlotArray J (d+2)) (x y : J) (t : Fin d → J) :
    (∑ u,pairLeg A 0 (Fin.succ 0) (twoCons x y t) u*b u)=
      ∑ i,row A i x*row A i y*pairRead A b t i := by
  rw [two_slot_sum]
  rw [sum_eq_single t]
  case h₀ =>
    intro u _ h
    simp only [head_pair_kernel,if_neg (Ne.symm h),zero_mul,Finset.sum_const_zero]
  case h₁ => simp
  simp only [head_pair_kernel,ite_true,Finset.sum_mul,pairRead,Finset.mul_sum]
  rw [Finset.sum_comm (s:=univ (α:=X))]
  apply sum_congr rfl
  intro w _
  rw [Finset.sum_comm (s:=univ (α:=X))]
  simp only [mul_assoc]


end
end SlabHeat3D
