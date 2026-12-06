import SlabHeat3D.PartitionEdges
import SlabHeat3D.RawAppellGram
namespace SlabHeat3D.EulerSum
open Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {α : Type*} [Fintype α] [DecidableEq α] (p : Finpartition (univ : Finset α))

variable {V E : Type*} (r : α → V) (a d : E → V)
    {t : Finset (DiagramVertex p V)}
    (closed : ∀ e,diagramStart p r a e ∈ t ↔ diagramEnd p r d e ∈ t)

include closed in
private theorem same_block {b : Finset α} (hb : b ∈ p.parts)
    {i j : α} (hi : i ∈ b) (hj : j ∈ b) :
    Sum.inl (r i) ∈ t ↔ Sum.inl (r j) ∈ t := by
  by_cases c : b.card=2
  · let k : PairBlock p := ⟨⟨b,hb⟩,c⟩
    have e : b={firstPair p k,lastPair p k} := (pair_labels p k).2
    have h : Sum.inl (r (firstPair p k)) ∈ t ↔ Sum.inl (r (lastPair p k)) ∈ t :=
      closed (.inr (.inl k))
    rw [e,mem_insert,mem_singleton] at hi hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> first | exact Iff.rfl | exact h | exact h.symm
  · let k : OtherBlock p := ⟨⟨b,hb⟩,c⟩
    exact (closed (.inr (.inr ⟨k,i,hi⟩))).symm.trans (closed (.inr (.inr ⟨k,j,hj⟩)))

private theorem constant_on_connected [Fintype V] (h : Connected a d) (P : V → Prop)
    (e : ∀ k,P (a k) ↔ P (d k)) (x y : V) : P x ↔ P y := by
  classical
  let s := univ.filter P
  have m (v) : v ∈ s ↔ P v := by simp [s]
  have u (k) : a k ∈ s ↔ d k ∈ s := by rw [m,m,e]
  have f (i j : V) (hi : P i) : P j :=
    (m j).mp (h s ⟨i,(m i).mpr hi⟩ u j)
  exact ⟨f x y,f y x⟩

variable {β L R D : Type*} [Fintype β] [DecidableEq β] [Fintype L] [Fintype R]
    (q : Finpartition (univ : Finset (α ⊕ β)))
    (l : α → L) (r' : β → R) (a₁ d₁ : E → L) (a₂ d₂ : D → R)

/-- A single mixed block suffices, including when it is a two-point
edge. Pure higher blocks attach to their own slot. -/
theorem diagram_connected (hl : Connected a₁ d₁) (hr : Connected a₂ d₂)
    (cross : q ∈ joinedPartitions (leftLabels α β) univ) :
    Connected (diagramStart q (Sum.map l r') (Sum.map a₁ a₂))
      (diagramEnd q (Sum.map l r') (Sum.map d₁ d₂)) := by
  intro t ht h
  obtain ⟨b,hb,⟨i,hi⟩,⟨j,hj⟩⟩ := mem_joined.mp cross
  obtain ⟨ib,il⟩ := mem_inter.mp hi
  obtain ⟨jb,jr⟩ := mem_sdiff.mp hj
  obtain ⟨x,_,rfl⟩ := mem_map.mp il
  cases j with
  | inl y => exact (jr (by simp [leftLabels])).elim
  | inr y =>
    have mixed : Sum.inl (Sum.inl (l x)) ∈ t ↔ Sum.inl (Sum.inr (r' y)) ∈ t :=
      same_block q _ _ _ h hb ib jb
    have left := constant_on_connected a₁ d₁ hl (fun v => Sum.inl (Sum.inl v) ∈ t)
      (fun e => h (.inl (.inl e)))
    have right := constant_on_connected a₂ d₂ hr (fun v => Sum.inl (Sum.inr v) ∈ t)
      (fun e => h (.inl (.inr e)))
    have old (v : L ⊕ R) : Sum.inl v ∈ t ↔ Sum.inl (Sum.inl (l x)) ∈ t := by
      cases v with
      | inl z => exact left z _
      | inr z => exact (right z _).trans mixed.symm
    have all (v) : v ∈ t ↔ Sum.inl (Sum.inl (l x)) ∈ t := by
      cases v with
      | inl z => exact old z
      | inr k =>
        obtain ⟨i,hi⟩ := q.nonempty_of_mem_parts k.val.property
        exact (h (.inr (.inr ⟨k,i,hi⟩))).trans (old _)
    obtain ⟨v,hv⟩ := ht
    exact fun w => (all w).mpr ((all v).mp hv)

variable [DecidableEq L] [DecidableEq R] [Fintype E] [Fintype D]

/-- R14 §1 assumes connected inputs, with even internal degree plus
free legs at each original vertex. These hypotheses give both graph
conditions of the Euler estimate for every surviving partition. -/
theorem partition_graph (hl : Connected a₁ d₁) (hr : Connected a₂ d₂)
    (el : ∀ v,Even (degree a₁ d₁ univ v+∑ i,if l i=v then 1 else 0))
    (er : ∀ v,Even (degree a₂ d₂ univ v+∑ i,if r' i=v then 1 else 0))
    (hq : q ∈ joinedEven (leftLabels α β) univ) :
    let a := diagramStart q (Sum.map l r') (Sum.map a₁ a₂)
    let d := diagramEnd q (Sum.map l r') (Sum.map d₁ d₂)
    Connected a d ∧ AllEven a d univ := by
  simp only [joinedEven,mem_filter] at hq
  obtain ⟨c,e⟩ := hq
  refine ⟨diagram_connected q l r' a₁ d₁ a₂ d₂ hl hr c,diagram_even q _ _ _ e ?_⟩
  rintro (v|v)
  · simp only [degree,Fintype.sum_sum_type]
    simpa [degree] using el v
  · simp only [degree,Fintype.sum_sum_type]
    simpa [degree] using er v

end
end SlabHeat3D.EulerSum
