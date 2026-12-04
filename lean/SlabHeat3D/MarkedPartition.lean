import SlabHeat3D.MomentPartitions

namespace SlabHeat3D
open Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {α : Type*} [DecidableEq α] {s : Finset α}

/-- Delete a marked block. Every other block lives on the complement. -/
def withoutBlock (p : Finpartition s) (b : p.parts) : Finpartition (s\b.val) :=
  p.ofSubset (erase_subset b.val p.parts) (by
    ext i
    simp only [mem_sup,id_eq,mem_erase,mem_sdiff]
    constructor
    · rintro ⟨t,⟨hne,ht⟩,hi⟩
      exact ⟨p.subset ht hi,fun hb => hne (p.eq_of_mem_parts ht b.property hi hb)⟩
    · rintro ⟨hi,hb⟩
      obtain ⟨t,ht,h⟩ := p.exists_mem hi
      exact ⟨t,⟨fun e => hb (e ▸ h),ht⟩,h⟩)

private abbrev BlockChoice (s : Finset α) := ↥(s.powerset.erase ∅)

private def withBlock (b : BlockChoice s) (q : Finpartition (s\b.val)) : Finpartition s :=
  q.extend (mem_erase.mp b.property).1
    (Finset.disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2)
    (sdiff_union_of_subset (mem_powerset.mp (mem_erase.mp b.property).2))

private theorem not_remaining (b : BlockChoice s) (q : Finpartition (s\b.val)) :
    b.val ∉ q.parts := by
  intro h
  obtain ⟨i,hi⟩ := q.nonempty_of_mem_parts h
  exact (mem_sdiff.mp (q.subset h hi)).2 hi

private def chosenBlock (p : Finpartition s) (b : p.parts) : BlockChoice s :=
  ⟨b.val,mem_erase.mpr ⟨p.ne_empty b.property,mem_powerset.mpr (p.subset b.property)⟩⟩

private def markEquiv (s : Finset α) :
    (Σ p : Finpartition s,↥p.parts) ≃ (Σ b : BlockChoice s,Finpartition (s\b.val)) where
  toFun x := ⟨chosenBlock x.1 x.2,withoutBlock x.1 x.2⟩
  invFun y := ⟨withBlock y.1 y.2,⟨y.1.val,mem_insert_self _ _⟩⟩
  left_inv := by
    rintro ⟨p,b⟩
    have e : withBlock (chosenBlock p b) (withoutBlock p b)=p :=
      Finpartition.ext (insert_erase b.property)
    apply Sigma.ext e
    exact (Subtype.heq_iff_coe_eq (by dsimp only; rw [e]; exact fun _ => Iff.rfl)).mpr rfl
  right_inv := by
    rintro ⟨b,q⟩
    have e : withoutBlock (withBlock b q) ⟨b.val,mem_insert_self _ _⟩=q :=
      Finpartition.ext (erase_insert (not_remaining b q))
    exact Sigma.ext rfl (heq_of_eq e)

/-- Sum first over the marked nonempty subset, then partition its complement. -/
theorem sum_marked_partition (s : Finset α) (F : Finset α → Finset (Finset α) → ℝ) :
    (∑ p : Finpartition s,∑ b ∈ p.parts,F b (p.parts.erase b))=
      ∑ b ∈ s.powerset.erase ∅,∑ q : Finpartition (s\b),F b q.parts := by
  have h := Equiv.sum_comp (markEquiv s)
    (fun y => F y.1.val y.2.parts)
  rw [Fintype.sum_sigma,Fintype.sum_sigma] at h
  change (∑ p : Finpartition s,∑ b : p.parts,F b.val (p.parts.erase b.val))=
    ∑ b : BlockChoice s,∑ q : Finpartition (s\b.val),F b.val q.parts at h
  rw [←Finset.sum_coe_sort _ (fun b => ∑ q : Finpartition (s\b),F b q.parts)]
  refine Eq.trans (Finset.sum_congr rfl ?_) h
  intro p _
  exact (Finset.sum_coe_sort p.parts (fun b => F b (p.parts.erase b))).symm

end
end SlabHeat3D
