import SlabHeat3D.MarkedLayout
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Matrix
variable {n M k d l : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "V" => slabVolume n M
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs


/-- Prepend one unmarked leg. It becomes the first free output label. -/
def skipMark (e : MarkLayout k d) : MarkLayout (k+1) (d+1) where
  toFun := Sum.elim (fun i => (e (.inl i)).succ)
    (Fin.cases 0 (fun i => (e (.inr i)).succ))
  invFun := Fin.cases (.inr 0) (fun i => Sum.map id Fin.succ (e.symm i))
  left_inv := by
    intro a
    cases a with
    | inl i => simp
    | inr i => cases i using Fin.cases <;> simp
  right_inv := by
    intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      obtain ⟨a,rfl⟩ := e.surjective i
      cases a <;> simp

theorem put_skip {X : Type*} (e : MarkLayout k d) (a : Fin 2 → X) (x : X) (t : Fin d → X) :
    putMarks (skipMark e) a (slotCons x t)=slotCons x (putMarks e a t) := by
  funext j
  cases j using Fin.cases with
  | zero => rfl
  | succ j =>
    obtain ⟨b,rfl⟩ := e.surjective j
    cases b <;> simp [putMarks,skipMark,slotCons]

theorem sum_slot_head {X Y : Type*} [Fintype X] [AddCommMonoid Y] (f : (Fin (k+1) → X) → Y) :
    (∑ t,f t)=∑ a,∑ t,f (slotCons a t) := by
  rw [←Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k+1) => X)) f,Fintype.sum_prod_type]
  rfl

theorem cons_tail_eta {X : Type*} (t : Fin (k+1) → X) :
    slotCons (t 0) (slotTail t)=t := by
  funext i; cases i using Fin.cases <;> simp [slotCons,slotTail]

end
end SlabHeat3D
