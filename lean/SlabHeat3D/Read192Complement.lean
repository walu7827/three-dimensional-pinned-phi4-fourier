import SlabHeat3D.Read192Replace
namespace SlabHeat3D.EulerSum
open Finset Set Matrix Filter NormedSpace
open scoped Matrix Topology Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "J" => SlabCoord S

variable {d : ℕ}
local notation "Lay" => MarkLayout (d+1+3) (d+1+1)
variable {e : MarkLayout (d+1+3) (d+1+1)} {r : Fin 2} {f : Fin (d+1+1)} {z : Fin (d+1+3)}
    (hm : (e (.inl r)).val<3) (hf : (e (.inr f)).val<3)
    (hz : z.val<3) (zm : z≠e (.inl r)) (zf : z≠e (.inr f))
    {q : Fin (d+1)} (hq : e (.inl (r.succAbove 0))=q.succ.succ.succ)

private theorem independent192 {Y : Type} (e : Lay) (r : Fin 2) (f : Fin (d+2))
    (x y : Y) (w : Fin (d+1) → Y) (i : Fin (d+1+3))
    (a : i≠e (.inl r)) (b : i≠e (.inl (r.succAbove 0))) (c : i≠e (.inr f)) :
    freshLabels e r f x x x w i=freshLabels e r f y y y w i := by
  obtain ⟨u,rfl⟩ := e.surjective i
  cases u with
  | inl j =>
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq (show j≠r from fun h => a (by rw [h]))
    have : l=0 := Subsingleton.elim _ _
    exact False.elim (b (by rw [this]))
  | inr j =>
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq (show j≠f from fun h => c (by rw [h]))
    simp only [fresh_free_label,place_other]

def complement192 (e : Lay) (r : Fin 2) (f : Fin (d+2)) (z : Fin (d+1+3)) (q : Fin (d+1))
    (w : Fin (d+1) → J) : J × (Fin d → J) :=
  let v := otherLabels e r f z (.inl (0,0,0),w)
  (v 0,fun i => slotTail v (q.succAbove i))

omit [NeZero M] in
include hm hf hz zm zf hq in
theorem split_labels192 (y : J) (w : Fin (d+1) → J) :
    otherLabels e r f z (y,w)=slotCons (complement192 e r f z q w).1
      (placeAt q y (complement192 e r f z q w).2) := by
  have hi : 3≤(e (.inl (r.succAbove 0))).val := by rw [hq]; simp
  funext i
  cases i using Fin.cases with
  | zero =>
    simp only [complement192,otherLabels,remainingSlots,slot_head_cons]
    exact independent192 e r f _ _ w z zm (by omega) zf
  | succ j =>
    change slotTail (otherLabels e r f z (y,w)) j=placeAt q y _ j
    simp only [otherLabels,remainingSlots,slot_tail_cons]
    by_cases h : j=q
    · subst j
      rw [place_same]
      change freshLabels e r f y y y w q.succ.succ.succ=y
      rw [←hq,fresh_mark_label,place_other]
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq h
    rw [place_other]
    simp only [complement192,otherLabels,remainingSlots,slot_tail_cons]
    let i := (q.succAbove l).succ.succ.succ
    have val : i.val=(q.succAbove l).val+3 := rfl
    exact independent192 e r f _ _ w i (by omega)
      (by rw [hq]; exact fun eq => q.succAbove_ne l (Fin.succ_injective _
        (Fin.succ_injective _ (Fin.succ_injective _ eq)))) (by omega)

omit [NeZero M] in
include hm hf hz zm zf hq in
theorem complement_injective192 : Function.Injective (complement192 (n:=n) (M:=M) e r f z q) := by
  intro v w eq
  have h : otherLabels e r f z ((.inl (0,0,0) : J),v)=otherLabels e r f z (.inl (0,0,0),w) := by
    rw [split_labels192 hm hf hz zm zf hq,split_labels192 hm hf hz zm zf hq,eq]
  exact congrArg Prod.snd (other_labels_injective hm hf hz zm zf h)

end
end SlabHeat3D.EulerSum
