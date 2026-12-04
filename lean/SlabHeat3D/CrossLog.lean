import SlabHeat3D.LabelledExponential
import SlabHeat3D.SplitSeries
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {α : Type*} [DecidableEq α] {s : Finset α}
local infixl:70 " ⋆ₛ " => subsetProduct

def MeetsBoth (A b : Finset α) : Prop := (b ∩ A).Nonempty ∧ (b\A).Nonempty

def crossingPartitions (A s : Finset α) : Finset (Finpartition s) := by
  classical
  exact Finset.univ.filter (fun p : Finpartition s => ∀ b ∈ p.parts,MeetsBoth A b)

theorem mem_crossing {A : Finset α} {p : Finpartition s} :
    p ∈ crossingPartitions A s ↔ ∀ b ∈ p.parts,MeetsBoth A b := by
  classical
  simp [crossingPartitions]

/-- R15 §3. Divide the joint moment series by both pure series. -/
def twoSlotSeries (A : Finset α) (f : Finset α → ℝ) :=
  f ⋆ₛ reciprocalMoment (splitMoments A f)

variable (A : Finset α) (f : Finset α → ℝ) (z : f ∅=1)
include z

theorem two_slot_factor : twoSlotSeries A f ⋆ₛ splitMoments A f=f := by
  have a : splitMoments A f ∅=1 := by simp [splitMoments,z]
  rw [twoSlotSeries,subset_product_assoc,subset_product_comm (reciprocalMoment _),
    reciprocal_moment_identity _ a,subset_product_unit]

theorem two_slot_unit : twoSlotSeries A f ∅=1 := by
  have e := congrFun (two_slot_factor A f z) ∅
  rw [subset_product_empty,z] at e
  simpa [splitMoments,z] using e

private theorem pure_log (h : ¬MeetsBoth A s) :
    partitionCumulant (splitMoments A f) s=partitionCumulant f s := by
  apply Finset.sum_congr rfl
  intro p _
  congr 1
  apply Finset.prod_congr rfl
  intro b hb
  have e : b ∩ A=∅ ∨ b\A=∅ := by
    by_contra! k
    exact h ⟨k.1.mono
      (inter_subset_inter (p.subset hb) (Finset.Subset.refl A)),
      k.2.mono
      (sdiff_subset_sdiff (p.subset hb) (Finset.Subset.refl A))⟩
  have u : (b ∩ A) ∪ (b\A)=b := by ext; simp only [mem_union,mem_inter,mem_sdiff]; tauto
  unfold splitMoments
  rcases e with e|e <;> rw [e] at u ⊢ <;> simp only [empty_union,union_empty] at u <;> simp [u,z]

theorem two_slot_log (hs : s.Nonempty) :
    (MeetsBoth A s → partitionCumulant (twoSlotSeries A f) s=partitionCumulant f s) ∧
    (¬MeetsBoth A s → partitionCumulant (twoSlotSeries A f) s=0) := by
  have e := labelled_log_product _ (splitMoments A f) (two_slot_unit A f z)
    (by simp [splitMoments,z]) hs
  rw [two_slot_factor A f z] at e
  constructor
  · intro h
    rw [split_cumulant_zero A f z h.1 h.2,add_zero] at e
    exact e.symm
  · intro h
    rw [pure_log A f z h] at e
    linarith

/-- Exponentiating leaves exactly the partitions all of whose blocks
touch both slots. This includes the empty partition at order zero. -/
theorem two_slot_expansion (s : Finset α) :
    twoSlotSeries A f s=∑ p ∈ crossingPartitions A s,∏ b ∈ p.parts,partitionCumulant f b := by
  classical
  rw [moment_from_log _ (two_slot_unit A f z),partitionExp,
    ←Finset.sum_subset (Finset.subset_univ (crossingPartitions A s))
      (f:=fun p => ∏ b ∈ p.parts,partitionCumulant (twoSlotSeries A f) b) (by
        intro p _ hp
        rw [mem_crossing] at hp
        push Not at hp
        obtain ⟨b,hb,h⟩ := hp
        exact Finset.prod_eq_zero hb ((two_slot_log A f z (p.nonempty_of_mem_parts hb)).2 h))]
  apply Finset.sum_congr rfl
  intro p hp
  exact Finset.prod_congr rfl (fun b hb =>
    (two_slot_log A f z (p.nonempty_of_mem_parts hb)).1 (mem_crossing.mp hp b hb))

end
end SlabHeat3D
