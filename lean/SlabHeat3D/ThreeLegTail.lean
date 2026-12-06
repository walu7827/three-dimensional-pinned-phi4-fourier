import SlabHeat3D.JoinedTailBound
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {n M k : ℕ} [NeZero M]
local notation "S" => Site n M
local notation "J" => SlabCoord (Site n M)

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
variable (X : WickDiagram n M (Fin (k+3)) V E) (v : V)

/-- As in R14 §2 the three designated labels are listed first.
The other labels keep their order, even for repeated coordinates. -/
def WickDiagram.threeAt : Prop :=
  X.r 0=v ∧ X.r (Fin.succ 0)=v ∧ X.r (Fin.succ (Fin.succ 0))=v

def WickDiagram.afterThree : WickDiagram n M (Fin k) V E where
  a := X.a
  d := X.d
  r := fun i => X.r i.succ.succ.succ
  weight := X.weight
  matrix := X.matrix
  row := fun i => X.row i.succ.succ.succ

omit [Fintype V] in
theorem after_three_pending (h : X.threeAt v) (ok : X.admissible) :
    X.afterThree.pending v 3 := by
  refine ⟨ok.1,fun u => ?_⟩
  have e := ok.2 u
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,h.1,h.2.1,h.2.2] at e
  simp only [WickDiagram.afterThree]
  split_ifs at * <;> rw [Nat.even_iff] at * <;> omega

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem after_three_bound {L : ℝ} (h : X.Bounded L) : X.afterThree.Bounded L :=
  ⟨h.one,h.weight,h.matrix,fun c i => h.column (fun _ => c i) i.succ.succ.succ⟩

/-- The first three rows are evaluated at the same summation label l.
This also covers rows whose nonzero columns have fixed offsets. -/
def WickDiagram.firstThree (l : S) (b : Fin (k+3) → J) :=
  X.row 0 l (b 0)*X.row (Fin.succ 0) l (b (Fin.succ 0))*
    X.row (Fin.succ (Fin.succ 0)) l (b (Fin.succ (Fin.succ 0)))

theorem three_factor (h : X.threeAt v) (b : Fin (k+3) → J) :
    X.tensor b=∑ l,X.firstThree l b*X.afterThree.baseTensor v l
      (fun j => b j.succ.succ.succ) := by
  unfold WickDiagram.tensor WickDiagram.baseTensor
  simp_rw [mul_sum]
  rw [sum_comm (s:=univ (α:=Site n M))]
  apply sum_congr rfl
  intro f _
  rw [sum_eq_single (f v)]
  · rw [if_pos rfl,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,
      h.1,h.2.1,h.2.2]
    simp only [WickDiagram.firstThree,WickDiagram.siteTensor,WickDiagram.siteWeight,
      WickDiagram.afterThree]
    ring
  · intro l _ ne
    rw [if_neg (Ne.symm ne),mul_zero]
  · simp

/-- The ordered Hilbert–Schmidt estimate at the original volume.
The cost uses only the fixed indices and original input bound. -/
theorem three_tail_mass {L : ℝ} (h : X.threeAt v) (ok : X.admissible)
    (bd : X.Bounded L) :
    (∑ l,cMass (X.afterThree.baseTensor v l))≤tailCost V E k L*slabVolume n M :=
  tail_mass _ _ (after_three_pending X v h ok) (after_three_bound X bd)

end
end SlabHeat3D.EulerSum
