import SlabHeat3D.EnergySlice
import SlabHeat3D.AppellLabels
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false


variable {X : Type*} {k : ℕ}

/-- Move a chosen occurrence to the head and keep every other label. -/
def pairedTail (j : Fin (k+1)) : Fin k ↪ Fin (k+1) :=
  ⟨fun r => Equiv.swap 0 j r.succ,(Equiv.swap 0 j).injective.comp (Fin.succ_injective k)⟩

theorem paired_tail_map (j : Fin (k+1)) :
    Finset.univ.map (pairedTail j)=Finset.univ.erase j := by
  ext i
  rw [mem_map,mem_erase]
  constructor
  · rintro ⟨r,_,rfl⟩
    refine ⟨?_,mem_univ _⟩
    exact fun e => Fin.succ_ne_zero r ((Equiv.swap 0 j).injective
      (e.trans (Equiv.swap_apply_left 0 j).symm))
  · rintro ⟨ne,_⟩
    have h : Equiv.swap 0 j i≠0 := fun e =>
      ne ((Equiv.swap 0 j).injective (e.trans (Equiv.swap_apply_right 0 j).symm))
    obtain ⟨r,hr⟩ := Fin.exists_succ_eq_of_ne_zero h
    exact ⟨r,mem_univ _,by change Equiv.swap 0 j r.succ=i; rw [hr,Equiv.swap_apply_self]⟩

theorem paired_tail_zero (a : Fin (k+1) → X) : a ∘ pairedTail 0=slotTail a := by
  funext i
  simp [pairedTail,slotTail]

theorem paired_tail_sum [Fintype X] [DecidableEq X] (j : Fin (k+1)) (x : X)
    (K : SlotArray X (k+1)) (hk : SlotSymmetric K) (f : SlotArray X k) :
    (∑ a,(if a j=x then (1:ℝ) else 0)*f (a ∘ pairedTail j)*K a)=
      ∑ t,f t*K (slotCons x t) := by
  let p := Equiv.swap (0 : Fin (k+1)) j
  have e (a : Fin (k+1) → X) : (slotPerm p a) ∘ pairedTail j=slotTail a := by
    funext i
    exact congrArg a (Equiv.swap_apply_self 0 j i.succ)
  have h (a : Fin (k+1) → X) : slotPerm p a j=a 0 :=
    congrArg a (Equiv.swap_apply_right 0 j)
  rw [←Equiv.sum_comp (slotPerm p)]
  simp_rw [e,h,hk p]
  rw [slot_sum_tail]
  simp [ite_mul]

end
end SlabHeat3D
