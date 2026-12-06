import SlabHeat3D.DiagramCovariance
import SlabHeat3D.PairMatrixComparison
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {n M : ℕ} [NeZero M]
local notation "S" => Site n M
variable {α β V E W D : Type*}

/-- A common upper bound, enlarged to at least one to cover the
unit weight of an inserted cumulant vertex. Each row matrix is read
on its position or momentum columns. -/
structure WickDiagram.Bounded (X : WickDiagram n M α V E) (L : ℝ) : Prop where
  one : 1≤L
  weight : ∀ v i,‖X.weight v i‖≤L
  matrix : ∀ e,‖energyOp (X.matrix e)‖≤L
  column : ∀ c i,‖energyOp (X.column c i)‖≤L

theorem WickDiagram.Bounded.paired {X : WickDiagram n M α V E} {Y : WickDiagram n M β W D}
    {L : ℝ} (x : X.Bounded L) (y : Y.Bounded L) : (X.paired Y).Bounded L := by
  refine ⟨x.one,?_,?_,?_⟩
  · rintro (v|v) i
    · exact (Complex.norm_conj _).le.trans (x.weight v i)
    · exact y.weight v i
  · rintro (e|e)
    · exact op_conj (x.matrix e)
    · exact y.matrix e
  · rintro c (i|i)
    · exact op_conj (x.column (fun j => c (.inl j)) i)
    · exact y.column (fun j => c (.inr j)) i

def edgeCost (ν L : ℝ) := max L (L*(twoPointCost ν*L))

variable [Fintype α] [DecidableEq α] (p : Finpartition (univ : Finset α))
    (A : Finset α) (c : α → Bool) (X : WickDiagram n M α V E)
variable {ν ε L : ℝ} (hν : 0<ν) (he : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one he hs
local notation "G" => gibbs n M ν 1 ε
local notation "H" => referenceGibbs U

theorem diagram_weight_bound (x : X.Bounded L) (v : DiagramVertex p V) (i : S) :
    ‖diagramWeight p X.weight v i‖≤L := by
  cases v with
  | inl v => exact x.weight v i
  | inr b => exact (norm_one : ‖(1:ℂ)‖=1).le.trans x.one

include he in
private theorem unchanged_edge {T : S → S → ℂ} (h : ‖energyOp T‖≤L) :
    ‖energyOp T‖≤edgeCost ν L ∧ ‖energyOp T‖≤edgeCost ν L ∧
    ‖energyOp (T-T)‖≤ε*edgeCost ν L := by
  have a := h.trans (le_max_left L (L*(twoPointCost ν*L)))
  refine ⟨a,a,?_⟩
  rw [sub_self]
  exact op_zero.trans (mul_nonneg he ((norm_nonneg _).trans a))

local notation "T" => partitionMatrix p
theorem diagram_matrix_bound (x : X.Bounded L) (e : DiagramEdge p E) :
    ‖energyOp (T H H A c X.matrix (X.column c) e)‖≤edgeCost ν L ∧
    ‖energyOp (T G H A c X.matrix (X.column c) e)‖≤edgeCost ν L ∧
    ‖energyOp (T G H A c X.matrix (X.column c) e-
      T H H A c X.matrix (X.column c) e)‖≤ε*edgeCost ν L := by
  rcases e with e| (b|i)
  · exact unchanged_edge he (x.matrix e)
  · obtain ⟨u,v,d⟩ := contracted_pair_comparison p hν he hs A c b _ (x.column c)
    have m := le_max_right L (L*(twoPointCost ν*L))
    exact ⟨u.trans m,v.trans m,d.trans (mul_le_mul_of_nonneg_left m he)⟩
  · exact unchanged_edge he (transpose_bound (x.column c i.2.val))

end
end SlabHeat3D.EulerSum
