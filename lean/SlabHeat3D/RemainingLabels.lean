import SlabHeat3D.FreshCoordinates
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false


/-- Separate the chosen coordinate from its ordered complement. -/
def placeAt {X : Type*} (s : Fin (k+1)) (x : X) (w : Fin k → X) :=
  (Fin.insertNthEquiv (fun _ => X) s) (x,w)

theorem place_same {X : Type*} (s : Fin (k+1)) (x : X) (w : Fin k → X) :
    placeAt s x w s=x := Fin.insertNth_apply_same (α:=fun _ => X) s x w

theorem place_other {X : Type*} (s : Fin (k+1)) (x : X) (w : Fin k → X) (i : Fin k) :
    placeAt s x w (s.succAbove i)=w i :=
  Fin.insertNth_apply_succAbove (α:=fun _ => X) s x w i

theorem sum_place {X Y : Type*} [Fintype X] [AddCommMonoid Y] (s : Fin (k+1))
    (f : (Fin (k+1) → X) → Y) :
    (∑ v,f v)=∑ x,∑ w,f (placeAt s x w) := by
  rw [←Equiv.sum_comp (Fin.insertNthEquiv (fun _ => X) s) f,Fintype.sum_prod_type]
  rfl

open scoped Matrix
variable {n M k d l : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord (Site n M)
local notation "V" => slabVolume n M
local notation "Mat" => Matrix (Site n M) (Site n M) ℝ
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg he hs

omit [NeZero M] in
theorem remaining_eq_iff {m f a : Fin (k+3)} (hm : m.val<3) (hf : f.val<3) (ha : a.val<3)
    (ne : m≠f) (am : a≠m) (af : a≠f) (v w : Fin (k+3) → J) :
    remainingSlots a v=remainingSlots a w ↔ ∀ i,i≠m → i≠f → v i=w i := by
  constructor
  · intro h i im iff'
    by_cases ia : i=a
    · subst i
      simpa only [remainingSlots,slot_head_cons] using congrFun h 0
    have p : 3 ≤ i.val := by omega
    let j : Fin k := ⟨i.val-3,by omega⟩
    have e : i=j.succ.succ.succ := by
      apply Fin.ext; simp [j]; omega
    rw [e]
    have t := congrArg slotTail h
    simp only [remainingSlots,slot_tail_cons] at t
    exact congrFun t j
  · intro h
    unfold remainingSlots
    rw [h a am af]
    have e : slotTail (slotTail (slotTail v))=slotTail (slotTail (slotTail w)) := by
      funext j
      have z : j.succ.succ.succ.val=j.val+3 := rfl
      exact h j.succ.succ.succ (by omega) (by omega)
    rw [e]

def freshLabels {X : Type*} (e : MarkLayout (k+3) (k+1)) (r : Fin 2) (s : Fin (k+1))
    (x y z : X) (w : Fin k → X) :=
  putMarks e (placeAt r x (fun _ => y)) (placeAt s z w)

theorem fresh_mark_label {X : Type*} (e : MarkLayout (k+3) (k+1)) (r : Fin 2) (s : Fin (k+1))
    (x y z : X) (w : Fin k → X) (q : Fin 2) :
    freshLabels e r s x y z w (e (.inl q))=placeAt r x (fun _ => y) q := by
  simp [freshLabels,putMarks]

theorem fresh_free_label {X : Type*} (e : MarkLayout (k+3) (k+1)) (r : Fin 2) (s : Fin (k+1))
    (x y z : X) (w : Fin k → X) (q : Fin (k+1)) :
    freshLabels e r s x y z w (e (.inr q))=placeAt s z w q := by
  simp [freshLabels,putMarks]

end
end SlabHeat3D
