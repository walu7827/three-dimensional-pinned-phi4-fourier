import SlabHeat3D.Pair194Matching
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix PacketTopology
open scoped Matrix Topology Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 8192
variable {k : ℕ}

local notation "L" => Fin k ⊕ Fin k
local notation "A₀" => leftLabels (Fin k) (Fin k)
local notation "Part" => Finpartition (Finset.univ : Finset L)

open Classical

private theorem right_partner194 (b : Finset L) (h : MeetsBoth A₀ b)
    (c : b.card=2) (i : Fin k) (hi : Sum.inl i ∈ b) :
    ∃ j,b=bond194 i j := by
  obtain ⟨x,hx⟩ := h.2
  cases x with
  | inl j => exact False.elim ((mem_sdiff.mp hx).2 (by simp [leftLabels]))
  | inr j =>
    refine ⟨j,(Finset.eq_of_subset_of_card_le ?_ (by simp [bond194,c])).symm⟩
    exact insert_subset hi (singleton_subset_iff.mpr (mem_sdiff.mp hx).1)

theorem onto194 (q : Part) (h : q ∈ crossingPartitions A₀ univ)
    (c : ∀ b ∈ q.parts,b.card=2) :
    ∃ σ,matching194 σ=q := by
  have single (i : Fin k) : ∃ j,bond194 i j ∈ q.parts := by
    obtain ⟨b,hb,hi⟩ := q.exists_mem (mem_univ (Sum.inl i))
    obtain ⟨j,rfl⟩ := right_partner194 b (mem_crossing.mp h b hb) (c b hb) i hi
    exact ⟨j,hb⟩
  choose f hf using single
  have inj : Function.Injective f := by
    intro i j e
    have t := q.eq_of_mem_parts (hf i) (hf j)
      (show Sum.inr (f i) ∈ _ by simp [bond194]) (by simp [bond194,e])
    have z : Sum.inl i ∈ bond194 j (f j) := by rw [←t]; simp [bond194]
    simpa [bond194] using z
  let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  refine ⟨σ,Finpartition.ext (Subset.antisymm ?_ ?_)⟩
  · intro b hb
    obtain ⟨i,_,rfl⟩ := mem_image.mp hb
    exact hf i
  intro b hb
  obtain ⟨x,hx⟩ := (mem_crossing.mp h b hb).1
  obtain ⟨i,_,rfl⟩ := mem_map.mp (mem_inter.mp hx).2
  have t := q.eq_of_mem_parts hb (hf i) (mem_inter.mp hx).1
    (show Sum.inl i ∈ _ by simp [bond194])
  rw [t]
  exact mem_image.mpr ⟨i,mem_univ _,rfl⟩

/-- Match distinct occurrences even when several coordinates coincide. -/
theorem permutations194 (f : Finset L → ℝ) :
    (∑ q ∈ crossingPartitions A₀ univ with (∀ b ∈ q.parts,b.card=2),
      ∏ b ∈ q.parts,f b)=∑ σ : Equiv.Perm (Fin k),∏ i,f (bond194 i (σ i)) := by
  symm
  refine sum_bij (fun σ _ => matching194 σ) (fun σ _ => matches194 σ)
    (fun _ _ _ _ h => unique194 h) ?_ (fun σ _ => (matching_product194 σ f).symm)
  intro q h
  obtain ⟨σ,e⟩ := onto194 q (mem_filter.mp h).1 (mem_filter.mp h).2
  exact ⟨σ,mem_univ _,e⟩

end
end SlabHeat3D.EulerSum
