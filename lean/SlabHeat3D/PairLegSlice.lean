import SlabHeat3D.PairLegKernel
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

theorem pair_leg_tail (A : Matrix X X ℝ) (r s : Fin d) (i j : J) (t u : Fin d → J) :
    pairLeg A r.succ s.succ (slotCons i t) (slotCons j u)=
      if i=j then pairLeg A r s t u else 0 := by
  have e : (r.succ≠s.succ ∧ ∀ k,k≠r.succ → k≠s.succ → slotCons i t k=slotCons j u k) ↔
      (i=j ∧ (r≠s ∧ ∀ k,k≠r → k≠s → t k=u k)) := by
    constructor
    · rintro ⟨a,h⟩
      refine ⟨by simpa using h 0 (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm,fun w => a (congrArg Fin.succ w),?_⟩
      intro k b c
      simpa [slotCons] using h k.succ (by simpa using b) (by simpa using c)
    · rintro ⟨w,a,h⟩
      refine ⟨by simpa using a,fun k => ?_⟩
      refine Fin.cases ?_ (fun l => ?_) k
      · simp [w]
      · simpa [slotCons] using h l
  unfold pairLeg
  simp only [e]
  by_cases w : i=j <;> simp [w,slotCons]

theorem pair_kernel_momentum (A : Matrix X X ℝ) (i : X) (j : J) (t u : Fin d → J) :
    pairKernel A (slotCons (.inr i) t) (slotCons j u)=
      if Sum.inr i=j then pairKernel A t u else 0 := by
  have l (s : Fin (d+1)) : pairLeg A 0 s (slotCons (.inr i) t) (slotCons j u)=0 := by
    simp [pairLeg,energyPositionRow]
  have r (s : Fin (d+1)) : pairLeg A s 0 (slotCons (.inr i) t) (slotCons j u)=0 := by
    simp [pairLeg,energyPositionRow]
  unfold pairKernel
  rw [Fin.sum_univ_succ]
  simp_rw [l,Fin.sum_univ_succ (f:=fun s => pairLeg A _ s (slotCons (.inr i) t) (slotCons j u))]
  simp_rw [r,pair_leg_tail]
  by_cases e : Sum.inr i=j <;> simp [e]


end
end SlabHeat3D
