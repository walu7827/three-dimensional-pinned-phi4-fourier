import SlabHeat3D.FixedGraphSums
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory
open scoped Matrix ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
universe u v w z

variable {ν : ℝ} {Ω : Type z} {s : Ω → Board ν}

variable {V : Type u} {E : Type v} [Fintype V] [DecidableEq V] [Fintype E] {k : ℕ}

/-- The number of terms and every input bound are chosen independently
of o. In particular no sum over the new site occurs outside a graph. -/
theorem expanded_branch (X : ∀ o,WickDiagram (s o).n (s o).M (Fin k) V E)
    (p : V) (a b : ℕ) (L : ℝ) (ok : ∀ o,(X o).pending p (a+b))
    (bd : ∀ o,(X o).Bounded L) :
    Expanded.{u,v,0,z} s (fun o => branch (s o).root (X o) p a b) := by
  induction b generalizing E k L with
  | zero =>
    induction a generalizing k with
    | zero =>
      let shape : DiagramShape.{u,v} := ⟨k,V,E⟩
      let T : GraphTerm s := ⟨shape,L,X,fun o =>
        ((X o).pending_zero p).mp (ok o),bd⟩
      have e : (fun o => branch (s o).root (X o) p 0 0)=T.eval := by
        funext o
        exact (atom_sum (X o) (s o).root).symm
      rw [e]
      exact expanded_one T
    | succ a ih =>
      have e (o) := branch_position (s o).pos (s o).nonneg (s o).small (X o) p a
      simp_rw [Board.root,e]
      exact ih (fun o => (X o).position p)
        (fun o => (X o).pending_position p (ok o)) (fun o => (bd o).position p)
  | succ b ih =>
    cases k with
    | zero =>
      have e (o) := branch_empty (s o).pos (s o).nonneg (s o).small (X o) p a b
      simp_rw [Board.root,e]
      exact expanded_zero s
    | succ k =>
      have e (o) := branch_link (s o).pos (s o).nonneg (s o).small (X o) p a b
      simp_rw [Board.root,e]
      apply expanded_sum (fun r o => branch (s o).root ((X o).link r p (s o).root) p a b)
      intro r
      exact ih (fun o => (X o).link r p (s o).root) (linkCost ν L)
        (fun o => (X o).pending_link r p _ (ok o))
        (fun o => WickDiagram.Bounded.link (s o).pos (s o).nonneg (s o).small (bd o) r p)

theorem expanded_force (X : ∀ o,WickDiagram (s o).n (s o).M (Fin k) V E)
    (L : ℝ) (ok : ∀ o,(X o).admissible) (bd : ∀ o,(X o).Bounded L) :
    Expanded.{u,v,0,z} s (fun o x =>
      -hartreePerturbation (s o).profile ((X o).test (s o).root) x) := by
  cases k with
  | zero =>
    have e (o) := force_empty (s o).pos (s o).nonneg (s o).small (X o)
    simp only [Board.profile,Board.root,e,neg_zero]
    exact expanded_zero s
  | succ k =>
    have e (o) := force_expansion (s o).pos (s o).nonneg (s o).small (X o)
    rw [show (fun o x => -hartreePerturbation (s o).profile ((X o).test (s o).root) x)=
      (fun o x => ∑ r,cubicGraph (s o).root (s o).profile ((X o).attachForce r) none x) from funext e]
    apply expanded_sum (fun r o => cubicGraph (s o).root (s o).profile
      ((X o).attachForce r) none)
    intro r
    have t (o) := cubic_graph_expansion (s o).pos (s o).nonneg (s o).small
      ((X o).attachForce r) none
    have h (a b : ℕ) (eq : a+b=3) := expanded_branch
      (fun o => (X o).attachForce r) none a b L
      (fun o => eq.symm ▸ (X o).pending_force r (ok o))
      (fun o => (bd o).attachForce r)
    rw [show (fun o => cubicGraph (s o).root (s o).profile ((X o).attachForce r) none)=_ from funext t]
    exact (((h 3 0 rfl).add (h 2 1 rfl).triple).add (h 1 2 rfl).triple).add (h 0 3 rfl)

end
end SlabHeat3D.EulerSum
