import SlabHeat3D.JoinedTailSum
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix ComplexConjugate Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {n M k : ℕ} [NeZero M]

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
variable (X : WickDiagram n M (Fin k) V E) (v : V)

omit [Fintype V] [DecidableEq V] [Fintype E] in
/-- Each matching edge sums over a physical coordinate. Split into
the two component blocks before applying the operator norms. -/
theorem tail_row_bound {L : ℝ} (h : X.Bounded L) (j : Fin k) :
    ‖energyOp (fun x y => ∑ i,conj (X.row j x i)*X.row j y i)‖≤L*L+L*L := by
  have b (t : Bool) := op_product (op_conj (h.column (fun _ => t) j))
    (transpose_bound (h.column (fun _ => t) j))
  simp_rw [Fintype.sum_sum_type]
  exact op_add_bound (b false) (b true)

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem tail_edge_bound {L : ℝ} (h : X.Bounded L) (e : TailEdge E k) :
    ‖energyOp (X.tailEdgeMatrix e)‖≤max L (L*L+L*L) := by
  rcases e with (e|(_|j))
  · exact (h.paired h |>.matrix e).trans (le_max_left _ _)
  · apply le_trans _ (h.one.trans (le_max_left _ _))
    apply energy_op_bound _ zero_le_one
    intro w
    simp [WickDiagram.tailEdgeMatrix]
  · exact (tail_row_bound X h j).trans (le_max_right _ _)

def tailCost (V E : Type*) [Fintype V] [Fintype E] (k : ℕ) (L : ℝ) :=
  (∏ _ : V ⊕ V,L)*∏ _ : TailEdge E k,max L (L*L+L*L)

/-- Only one volume remains after the common site is identified.
No factorial or permutation sum occurs in this ordered contraction. -/
theorem tail_mass {L : ℝ} (h : X.pending v 3) (b : X.Bounded L) :
    (∑ l,cMass (X.baseTensor v l))≤tailCost V E k L*slabVolume n M := by
  classical
  letI : Nonempty (V ⊕ V) := ⟨Sum.inl v⟩
  have t := graph_bound (tail_even X v h) (tail_connected X v h)
    (tail_edge_bound X b) (fun _ => zero_le_one.trans b.one) (b.paired b).weight
  rw [←tail_graph_sum,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
    (sum_nonneg (fun _ _ => c_mass_nonneg _)),
    show (Fintype.card (Site n M):ℝ)=slabVolume n M by simp [Site,slabVolume,area,pow_two],
    mul_comm (slabVolume n M)] at t
  exact t

end
end SlabHeat3D.EulerSum
