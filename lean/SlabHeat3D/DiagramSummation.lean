import SlabHeat3D.DiagramSites
namespace SlabHeat3D.EulerSum
open Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {α : Type*} [Fintype α] [DecidableEq α] (p : Finpartition (univ : Finset α))

variable {V E S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [Fintype E]

/-- Keep the pair sites as the innermost sum so that each pair can
be read as one matrix edge. All other indices are precisely those in
blockGraph, including the empty tuples at the original vertices. -/
theorem sum_diagram_sites (F : (V → S) → (α → S) → ℂ)
    (G : (DiagramVertex p V → S) → (∀ v : DiagramVertex p V,extraSite p v → S) →
      (PairBlock p → S × S) → ℂ)
    (h : ∀ f z,F f z=G (Sum.elim f (groupSites p S z).2.1)
      (extraAssignment p S (groupSites p S z).2.2) (groupSites p S z).1) :
    (∑ f,∑ z,F f z)=∑ u,∑ v,∑ y,G u v y := by
  rw [←(Equiv.sumArrowEquivProdArrow V (OtherBlock p) S).symm.sum_comp
    (fun u => ∑ v,∑ y,G u v y),Fintype.sum_prod_type]
  apply sum_congr rfl
  intro f _
  have t : (∑ z,F f z)=∑ y : (PairBlock p → S × S) ×
      (OtherBlock p → S) × (∀ b,Rest p b → S),
      G (Sum.elim f y.2.1) (extraAssignment p S y.2.2) y.1 :=
    Fintype.sum_equiv (groupSites p S) _ _ (h f)
  rw [t,Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type (α₂:=∀ b,Rest p b → S)]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [sum_comm]
  exact (extraAssignment (V:=V) p S).sum_comp
    (fun v => ∑ y,G (Sum.elim f u) v y)

def diagramMatrix (A : E → S → S → ℂ) (R : α → S → S → ℂ)
    (P : PairBlock p → S → S → ℂ) : DiagramEdge p E → S → S → ℂ
  | .inl e => A e
  | .inr (.inl b) => P b
  | .inr (.inr i) => fun x y => R i.2.val y x

omit [Fintype V] [DecidableEq V] [Fintype S] in
/-- Expand the product in the diagram with arbitrary pair matrices.
The higher-block leg reads the shifted site as the row index, hence
the transpose of the corresponding input row matrix. -/
theorem diagram_edges (r : α → V) (a d : E → V)
    (A : E → S → S → ℂ) (R : α → S → S → ℂ) (P : PairBlock p → S → S → ℂ)
    (f : V → S) (z : α → S) :
    let u := Sum.elim f (groupSites p S z).2.1
    let v := extraAssignment (V:=V) p S (groupSites p S z).2.2
    (∏ e,diagramMatrix p A R P e
      ((diagramLeg p r a e).elim (u (diagramStart p r a e)) (v (diagramStart p r a e)))
      (u (diagramEnd p r d e)))=
    (∏ e,A e (f (a e)) (f (d e)))*
      ((∏ b,P b (f (r (firstPair p b))) (f (r (lastPair p b))))*
        ∏ i : BlockLeg p,R i.2.val (f (r i.2.val)) (z i.2.val)) := by
  intro u v
  rw [Fintype.prod_sum_type,Fintype.prod_sum_type]
  refine congrArg (_ * ·) (congrArg (_ * ·) (prod_congr rfl ?_))
  intro i _
  exact congrArg (R i.2.val (f (r i.2.val))) (diagram_leg_site p r a f z i)

end
end SlabHeat3D.EulerSum
