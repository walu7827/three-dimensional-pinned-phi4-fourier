import Mathlib.Order.Partition.Finpartition
import SlabHeat3D.GibbsProduct

namespace SlabHeat3D
open Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {α : Type*} [DecidableEq α] {s : Finset α}

/-- Joint cumulant of labelled factors, in terms of their subset moments.
The formula is used for nonempty sets. Repeated observables retain their labels. -/
def cumulantWeight (k : ℕ) : ℝ := (-1:ℝ)^(k-1)*((k-1).factorial:ℝ)

def partitionCumulant (M : Finset α → ℝ) (s : Finset α) : ℝ :=
  ∑ p : Finpartition s,cumulantWeight p.parts.card*∏ b ∈ p.parts,M b

/-- Each label remembers a representative of its own block. -/
private def blockCode (p : Finpartition s) (i : s) : s :=
  let h := p.part_nonempty.mpr i.property
  ⟨h.choose,p.part_subset _ h.choose_spec⟩

private theorem code_same (p : Finpartition s) (i j : s) :
    blockCode p i=blockCode p j ↔ p.part i.val=p.part j.val := by
  constructor
  · intro e
    have hi : (blockCode p i).val ∈ p.part i.val := (p.part_nonempty.mpr i.property).choose_spec
    have hj : (blockCode p j).val ∈ p.part j.val := (p.part_nonempty.mpr j.property).choose_spec
    rw [e] at hi
    exact p.eq_of_mem_parts (p.part_mem.mpr i.property) (p.part_mem.mpr j.property) hi hj
  · intro e
    apply Subtype.ext
    change (p.part_nonempty.mpr i.property).choose=(p.part_nonempty.mpr j.property).choose
    congr 1
    rw [e]

private theorem code_injective : Function.Injective (blockCode (s:=s)) := by
  have same {p q : Finpartition s} (e : blockCode p=blockCode q) (i : s) :
      p.part i.val=q.part i.val := by
    ext a
    by_cases h : a ∈ s
    · let j : s := ⟨a,h⟩
      rw [p.mem_part_iff_part_eq_part h i.property,q.mem_part_iff_part_eq_part h i.property,
        ←code_same p j i,←code_same q j i,e]
    · exact iff_of_false (fun ha => h (p.part_subset _ ha)) (fun ha => h (q.part_subset _ ha))
  have sub {p q : Finpartition s} (e : blockCode p=blockCode q) : p.parts ⊆ q.parts := by
    intro b hb
    obtain ⟨i,hi⟩ := p.nonempty_of_mem_parts hb
    have h := p.subset hb hi
    rw [←p.part_eq_of_mem hb hi,same e ⟨i,h⟩]
    exact q.part_mem.mpr h
  exact fun _ _ e => Finpartition.ext (Finset.Subset.antisymm (sub e) (sub e.symm))

theorem labelled_partition_count (s : Finset α) :
    Fintype.card (Finpartition s)≤s.card^s.card := by
  simpa only [Fintype.card_fun,Fintype.card_coe] using
    Fintype.card_le_of_injective _ (code_injective (s:=s))

theorem cumulant_weight_bound (p : Finpartition s) :
    |cumulantWeight p.parts.card|≤(s.card.factorial:ℝ) := by
  rw [cumulantWeight,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,Nat.abs_cast]
  exact_mod_cast Nat.factorial_le (le_trans (Nat.sub_le _ _) p.card_parts_le_card)

end
end SlabHeat3D
