import SlabHeat3D.FourthReturnBounds
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {n M k : ℕ} [NeZero M]
local notation "S" => Site n M

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
variable (X : WickDiagram n M (Fin k) V E) (v : V)

/-- The identity edge (inr none) enforces equality of the two base
sites. All remaining cross edges match the original occurrence labels. -/
abbrev TailEdge (E : Type*) (k : ℕ) := (E ⊕ E) ⊕ Option (Fin k)

def WickDiagram.tailFrom : TailEdge E k → V ⊕ V :=
  Sum.elim (Sum.map X.a X.a) (fun i => Sum.inl (i.elim v X.r))

def WickDiagram.tailTo : TailEdge E k → V ⊕ V :=
  Sum.elim (Sum.map X.d X.d) (fun i => Sum.inr (i.elim v X.r))

def WickDiagram.tailEdgeMatrix : TailEdge E k → S → S → ℂ :=
  Sum.elim (X.paired X).matrix (fun i => i.elim
    (fun x y => if x=y then 1 else 0)
    (fun j x y => ∑ b,conj (X.row j x b)*X.row j y b))

omit [Fintype E] in
private theorem tail_copy (h : Connected X.a X.d) (f : V → V ⊕ V)
    (s : Finset (V ⊕ V)) (e : ∀ j,f (X.a j) ∈ s ↔ f (X.d j) ∈ s)
    (u w : V) (t : f u ∈ s) : f w ∈ s := by
  let q := univ.filter (fun i => f i ∈ s)
  have m (i) : i ∈ q ↔ f i ∈ s := by simp [q]
  exact (m w).mp (h q ⟨u,(m u).mpr t⟩ (fun j => by rw [m,m,e]) w)

theorem tail_connected (h : X.pending v 3) : Connected (X.tailFrom v) (X.tailTo v) := by
  intro s hs e
  have l := tail_copy X h.1 Sum.inl s (fun j => e (.inl (.inl j)))
  have r := tail_copy X h.1 Sum.inr s (fun j => e (.inl (.inr j)))
  have b : Sum.inl v ∈ s ↔ Sum.inr v ∈ s := e (.inr none)
  have p : Sum.inl v ∈ s := by
    obtain ⟨u,t⟩ := hs
    cases u with
    | inl u => exact l u v t
    | inr u => exact b.mpr (r u v t)
  rintro (w|w)
  · exact l v w p
  · exact r v w (b.mp p)

omit [Fintype V] in
theorem tail_even (h : X.pending v 3) : AllEven (X.tailFrom v) (X.tailTo v) univ := by
  classical
  intro u
  cases u <;> rename_i w
  all_goals
    have t := h.2 w
    unfold degree at *
    simp only [WickDiagram.tailFrom,WickDiagram.tailTo,Fintype.sum_sum_type,Fintype.sum_option,
      Sum.map_inl,Sum.map_inr,Sum.elim_inl,Sum.elim_inr,Option.elim,Sum.inl.injEq,
      Sum.inr.injEq,reduceCtorEq,ite_false,add_zero,zero_add,sum_const_zero,Nat.even_iff] at *
    split_ifs at * <;> omega

end
end SlabHeat3D.EulerSum
