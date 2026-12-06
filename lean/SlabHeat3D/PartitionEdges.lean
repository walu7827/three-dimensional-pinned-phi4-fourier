import SlabHeat3D.PhysicalWickBlocks
import SlabHeat3D.PhysicalGraphComparison
namespace SlabHeat3D.EulerSum
open Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {α : Type*} [Fintype α] [DecidableEq α] (p : Finpartition (univ : Finset α))

/-- A pair contributes one matrix edge. Every other surviving block
contributes a vertex, with an outgoing row for each occurrence. -/
abbrev PairBlock := {b : p.parts // b.val.card=2}
abbrev OtherBlock := {b : p.parts // ¬b.val.card=2}
abbrev BlockLeg := Σ b : OtherBlock p, ↥b.val.val

def firstPair (b : PairBlock p) : α := (card_eq_two.mp b.property).choose
def lastPair (b : PairBlock p) : α := (card_eq_two.mp b.property).choose_spec.choose

theorem pair_labels (b : PairBlock p) :
    firstPair p b≠lastPair p b ∧ b.val.val={firstPair p b,lastPair p b} :=
  (card_eq_two.mp b.property).choose_spec.choose_spec

theorem sum_over_blocks (f : α → ℕ) :
    (∑ b : PairBlock p,(f (firstPair p b)+f (lastPair p b)))+
    (∑ i : BlockLeg p,f i.2.val)=∑ i,f i := by
  let g := fun b : p.parts => ∑ i ∈ b.val,f i
  have e (b : PairBlock p) : f (firstPair p b)+f (lastPair p b)=g b.val := by
    unfold g
    rw [(pair_labels p b).2,sum_pair (pair_labels p b).1]
  have u (b : OtherBlock p) : (∑ i : ↥b.val.val,f i.val)=g b.val :=
    sum_coe_sort _ _
  rw [Fintype.sum_sigma]
  simp_rw [e,u]
  rw [Fintype.sum_subtype_add_sum_subtype (fun b : p.parts => b.val.card=2) g]
  unfold g
  rw [sum_coe_sort p.parts (fun b => ∑ i ∈ b,f i)]
  have h := sum_biUnion (f:=f) (t:=id) p.supIndep.pairwiseDisjoint
  rw [p.biUnion_parts] at h
  exact h.symm

variable {V E : Type*}
abbrev DiagramVertex (V : Type*) := V ⊕ OtherBlock p
abbrev DiagramEdge (E : Type*) := E ⊕ PairBlock p ⊕ BlockLeg p

def diagramStart (r : α → V) (a : E → V) : DiagramEdge p E → DiagramVertex p V
  | .inl e => .inl (a e)
  | .inr (.inl b) => .inl (r (firstPair p b))
  | .inr (.inr i) => .inr i.1

def diagramEnd (r : α → V) (d : E → V) : DiagramEdge p E → DiagramVertex p V
  | .inl e => .inl (d e)
  | .inr (.inl b) => .inl (r (lastPair p b))
  | .inr (.inr i) => .inl (r i.2.val)

variable [DecidableEq V] [Fintype E] (r : α → V) (a d : E → V)

/-- At an original vertex the number of open legs is added to
the internal degree. Both ends of every loop count. -/
theorem original_degree (v : V) :
    degree (diagramStart p r a) (diagramEnd p r d) univ (.inl v)=
      degree a d univ v+∑ i,if r i=v then 1 else 0 := by
  rw [degree,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [diagramStart,diagramEnd,Sum.inl.injEq,reduceCtorEq,if_false,zero_add]
  exact congrArg (degree a d univ v+·) (sum_over_blocks p (fun i => if r i=v then 1 else 0))

theorem other_degree (b : OtherBlock p) :
    degree (diagramStart p r a) (diagramEnd p r d) univ (.inr b)=b.val.val.card := by
  rw [degree,Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sigma]
  simp only [diagramStart,diagramEnd,reduceCtorEq,if_false,Sum.inr.injEq,add_zero,
    sum_const_zero,zero_add]
  rw [sum_eq_single b]
  · simp
  · intro c _ h
    simp [h]
  · simp

theorem diagram_even (ev : ∀ b ∈ p.parts,Even b.card)
    (hv : ∀ v,Even (degree a d univ v+∑ i,if r i=v then 1 else 0)) :
    AllEven (diagramStart p r a) (diagramEnd p r d) univ := by
  rintro (v|b)
  · rw [original_degree]
    exact hv v
  · rw [other_degree]
    exact ev _ b.val.property

end
end SlabHeat3D.EulerSum
