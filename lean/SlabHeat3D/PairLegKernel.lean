import SlabHeat3D.MomentumBlocks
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

/-- Kernel for an ordered pair, with zero diagonal in the leg indices.
All untouched labels must agree, including repeated labels. -/
def pairLeg (A : Matrix X X ℝ) (r s : Fin d) (t u : Fin d → J) : ℝ :=
  if r≠s ∧ ∀ k,k≠r → k≠s → t k=u k then
    ∑ i,row A i (t r)*row A i (t s)*(row A i (u r)*row A i (u s))
  else 0

def pairKernel (A : Matrix X X ℝ) (t u : Fin d → J) :=
  (∑ r,∑ s,pairLeg A r s t u)/2

theorem pair_leg_exchange (A : Matrix X X ℝ) (r s : Fin d) (t u : Fin d → J) :
    pairLeg A r s t u=pairLeg A r s u t := by
  have e : (∀ k,k≠r → k≠s → t k=u k) ↔ (∀ k,k≠r → k≠s → u k=t k) :=
    ⟨fun h k a b => (h k a b).symm,fun h k a b => (h k a b).symm⟩
  unfold pairLeg
  simp only [e]
  split
  · exact sum_congr rfl fun _ _ => mul_comm _ _
  · rfl

theorem pair_leg_perm (A : Matrix X X ℝ) (p : Equiv.Perm (Fin d))
    (r s : Fin d) (t u : Fin d → J) :
    pairLeg A r s (slotPerm p t) (slotPerm p u)=pairLeg A (p r) (p s) t u := by
  have e : (r≠s ∧ ∀ k,k≠r → k≠s → slotPerm p t k=slotPerm p u k) ↔
      (p r≠p s ∧ ∀ k,k≠p r → k≠p s → t k=u k) := by
    constructor
    · rintro ⟨a,h⟩
      refine ⟨p.injective.ne a,fun k => ?_⟩
      obtain ⟨j,rfl⟩ := p.surjective k
      exact fun b c => h j (fun w => b (congrArg p w)) (fun w => c (congrArg p w))
    · rintro ⟨a,h⟩
      exact ⟨fun w => a (congrArg p w),fun k b c => h (p k) (p.injective.ne b) (p.injective.ne c)⟩
  simp only [pairLeg,e]
  rfl

theorem pair_kernel_exchange (A : Matrix X X ℝ) (t u : Fin d → J) :
    pairKernel A t u=pairKernel A u t := by
  unfold pairKernel
  simp_rw [pair_leg_exchange A _ _ t u]

theorem pair_kernel_perm (A : Matrix X X ℝ) (p : Equiv.Perm (Fin d)) (t u : Fin d → J) :
    pairKernel A (slotPerm p t) (slotPerm p u)=pairKernel A t u := by
  unfold pairKernel
  simp_rw [pair_leg_perm]
  congr 1
  refine Eq.trans ?_ (Equiv.sum_comp p (fun r => ∑ s,pairLeg A r s t u))
  exact sum_congr rfl fun r _ => Equiv.sum_comp p (fun s => pairLeg A (p r) s t u)


end
end SlabHeat3D
