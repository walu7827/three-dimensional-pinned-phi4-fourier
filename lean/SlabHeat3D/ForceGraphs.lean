import SlabHeat3D.WickSumBounds
import SlabHeat3D.HarmonicDirections
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory
open scoped Matrix ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {n M k : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "Root" => Matrix S S ℝ

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

/-- Count the remaining position legs at the marked vertex before
deciding which of them contract. -/
def WickDiagram.pending (X : WickDiagram n M (Fin k) V E) (v : V) (m : ℕ) :=
  Connected X.a X.d ∧ ∀ u,Even (degree X.a X.d univ u+
    (∑ j,if X.r j=u then 1 else 0)+(if v=u then m else 0))

variable (X : WickDiagram n M (Fin (k+1)) V E) (r : Fin (k+1))

/-- The edge none reads the differentiated momentum column. It is
present even when all three new positions contract. -/
def WickDiagram.attachForce : WickDiagram n M (Fin k) (Option V) (Option E) where
  a := fun e => some (e.elim (X.r r) X.a)
  d := fun e => e.map X.d
  r := fun j => some (X.r (pairedTail r j))
  weight := fun u => u.elim (fun _ => 1) X.weight
  matrix := fun e => e.elim (fun x l => X.row r x (.inr l)) X.matrix
  row := X.row ∘ pairedTail r

/-- Contract an old labelled leg against a new position at v. -/
def WickDiagram.link (v : V) (W : Root) : WickDiagram n M (Fin k) V (Option E) where
  a := fun e => e.elim (X.r r) X.a
  d := fun e => e.elim v X.d
  r := X.r ∘ pairedTail r
  weight := X.weight
  matrix := fun e => e.elim (fun x l => ∑ j,X.row r x j*
    (energyLeg 1 j (harmonicVector W (siteLeg l)):ℂ)) X.matrix
  row := X.row ∘ pairedTail r

def WickDiagram.position (Y : WickDiagram n M (Fin k) V E) (v : V) :
    WickDiagram n M (Fin (k+1)) V E where
  a := Y.a
  d := Y.d
  r := slotCons v Y.r
  weight := Y.weight
  matrix := Y.matrix
  row := slotCons (fun l j => if j=Sum.inl l then 1 else 0) Y.row

omit [Fintype V] in
theorem WickDiagram.pending_zero (Y : WickDiagram n M (Fin k) V E) (v : V) :
    Y.pending v 0 ↔ Y.admissible := by simp [pending,admissible]

omit [Fintype V] in
theorem WickDiagram.pending_position (Y : WickDiagram n M (Fin k) V E)
    (v : V) {m : ℕ} (h : Y.pending v (m+1)) : (Y.position v).pending v m := by
  refine ⟨h.1,fun u => ?_⟩
  have e := h.2 u
  simp only [position,Fin.sum_univ_succ,slotCons,Fin.cons_zero,Fin.cons_succ]
  split_ifs at * <;> rw [Nat.even_iff] at * <;> omega

omit [Fintype V] [Fintype E] in
private theorem split_count (u : V) :
    (∑ j,if X.r j=u then 1 else 0)=(if X.r r=u then 1 else 0)+
      ∑ j,if X.r (pairedTail r j)=u then 1 else 0 := by
  rw [←add_sum_erase univ (fun j => if X.r j=u then 1 else 0) (mem_univ r),
    ←paired_tail_map,sum_map]

omit [Fintype V] in
theorem WickDiagram.pending_link (v : V) (W : Root) {m : ℕ}
    (h : X.pending v (m+1)) : (X.link r v W).pending v m := by
  refine ⟨fun t ht e => h.1 t ht (fun j => e (some j)),fun u => ?_⟩
  have a := h.2 u
  rw [split_count X r] at a
  simp only [link,degree,Fintype.sum_option,Option.elim,Function.comp_apply]
  unfold degree at a
  split_ifs at * <;> rw [Nat.even_iff] at * <;> omega

theorem WickDiagram.pending_force (h : X.admissible) :
    (X.attachForce r).pending none 3 := by
  constructor
  · intro t ht e
    have a : some (X.r r) ∈ t ↔ none ∈ t := e none
    let b := univ.filter (fun u => some u ∈ t)
    have m (u) : u ∈ b ↔ some u ∈ t := by simp [b]
    have p : b.Nonempty := by
      obtain ⟨_|u,hu⟩ := ht
      · exact ⟨_,(m _).mpr (a.mpr hu)⟩
      · exact ⟨_,(m _).mpr hu⟩
    have q (u) := (m u).mp (h.1 b p (fun j => (m _).trans
      ((show some (X.a j) ∈ t ↔ some (X.d j) ∈ t from e (some j)).trans (m _).symm)) u)
    exact fun u => Option.casesOn u (a.mp (q _)) q
  · intro u
    cases u with
    | none =>
      unfold degree
      rw [Fintype.sum_option]
      have ne (v : V) : some v ≠ (none : Option V) := nofun
      simp [attachForce,ne,Nat.even_iff]
    | some u =>
      have a := h.2 u
      rw [split_count X r] at a
      simp [attachForce,degree,Fintype.sum_option]
      simp [degree] at a
      simp only [Nat.even_iff] at *
      omega

end
end SlabHeat3D.EulerSum
