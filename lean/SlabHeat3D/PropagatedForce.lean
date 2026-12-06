import SlabHeat3D.ExpandedBranches
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory
open scoped Matrix ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
universe u v w z

variable {ν L : ℝ} {ι : Type w} [Fintype ι] (a : ι → DiagramShape.{u,v})

/-- All varying inputs of (120), including the time and the actual
coefficient arrays. Oddness belongs to the sum. -/
structure ForceInput (ν L : ℝ) (a : ι → DiagramShape.{u,v}) where
  board : Board ν
  time : ℝ
  ht : 0≤time
  X : ∀ i,(a i).Input board.n board.M
  ok : ∀ i,(X i).admissible
  bd : ∀ i,(X i).Bounded L
  odd : ∀ x,diagramSum a X board.root (slabReflection x)= -diagramSum a X board.root x

variable (p : ForceInput ν L a)
def ForceInput.evolved (i : ι) : (a i).Input p.board.n p.board.M :=
  (p.X i).right (physicalEvolution p.board.root p.time)

def ForceInput.propagated :=
  harmonicTransition p.board.root p.time (diagramSum a p.X p.board.root)

def ForceInput.forced := hartreePerturbation p.board.profile (ForceInput.propagated a p)

theorem propagated_force_sum :
    (fun x => -ForceInput.forced a p x)=fun x => ∑ i,-hartreePerturbation p.board.profile
      ((ForceInput.evolved a p i).test p.board.root) x := by
  have e : ForceInput.propagated a p=fun x => ∑ i,(ForceInput.evolved a p i).test p.board.root x := by
    unfold ForceInput.propagated Board.root
    rw [sum_transition p.board.pos p.board.nonneg p.board.small a p.X p.ht]
    funext x
    exact sum_congr rfl fun i _ => congrFun (diagram_transition p.board.pos
      p.board.nonneg p.board.small (p.X i) p.ht) x
  unfold ForceInput.forced
  rw [e,force_sum _ (fun i => (ForceInput.evolved a p i).test p.board.root)
    (fun i => energy_tensor_growth _ _ _)]
  simp only [sum_neg_distrib]

theorem propagated_force_expanded (ν L : ℝ) :
    Expanded.{u,v,w,_} (fun p : ForceInput ν L a => p.board)
      (fun p x => -ForceInput.forced a p x) := by
  rw [show (fun (p : ForceInput ν L a) x => -ForceInput.forced a p x)=
      (fun p x => ∑ i,-hartreePerturbation p.board.profile
        ((ForceInput.evolved a p i).test p.board.root) x) from funext (propagated_force_sum a)]
  apply expanded_sum (fun i (p : ForceInput ν L a) x =>
    -hartreePerturbation p.board.profile ((ForceInput.evolved a p i).test p.board.root) x)
  intro i
  exact expanded_force (s:=fun p : ForceInput ν L a => p.board)
    (fun p => ForceInput.evolved a p i) (propagatedCost ν L)
    (fun p => p.ok i) (fun p => WickDiagram.Bounded.evolve p.board.pos p.board.nonneg
      p.board.small (p.bd i) p.ht)

end
end SlabHeat3D.EulerSum
