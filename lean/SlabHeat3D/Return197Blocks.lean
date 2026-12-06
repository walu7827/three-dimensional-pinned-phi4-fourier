import SlabHeat3D.Return197Keep
namespace SlabHeat3D.EulerSum
open Finset
noncomputable section
variable {k : ℕ}
local notation "P" => Equiv.Perm (Fin (k+3))
local notation "G" => Equiv.Perm (Fin 3) × Equiv.Perm (Fin k)

def labels197 (k : ℕ) : Fin 3 ⊕ Fin k ≃ Fin (k+3) :=
  finSumFinEquiv.trans (finCongr (Nat.add_comm 3 k))

theorem newest_iff197 (σ : P) :
    σ ∈ newest197 k ↔ ∀ i : Fin 3,(σ (labels197 k (.inl i))).val<3 := by
  classical
  simp only [newest197,mem_filter,mem_univ,true_and,hasOld197,not_or,not_le]
  constructor
  · rintro ⟨a,b,c⟩ i
    fin_cases i
    · exact a
    · exact b
    · exact c
  · exact fun h => ⟨h 0,h 1,h 2⟩

def blocks197 (g : G) : P :=
  (labels197 k).symm.trans ((g.1.sumCongr g.2).trans (labels197 k))

theorem block_left197 (g : G) (i : Fin 3) :
    blocks197 g (labels197 k (.inl i))=labels197 k (.inl (g.1 i)) := by
  simp [blocks197]

theorem block_right197 (g : G) (i : Fin k) :
    blocks197 g (labels197 k (.inr i))=labels197 k (.inr (g.2 i)) := by
  simp [blocks197]

theorem blocks_inj197 : Function.Injective (blocks197 (k:=k)) := by
  intro g h eq
  apply Prod.ext
  · apply Equiv.ext; intro i
    apply Sum.inl.inj (β:=Fin k)
    apply (labels197 k).injective
    rw [←block_left197,←block_left197,eq]
  · apply Equiv.ext; intro i
    apply Sum.inr.inj (α:=Fin 3)
    apply (labels197 k).injective
    rw [←block_right197,←block_right197,eq]

theorem newest_blocks197 : newest197 k=univ.image blocks197 := by
  classical
  ext σ
  rw [newest_iff197,mem_image]
  constructor
  · intro h
    let L := labels197 k
    have left (i : Fin 3) : ∃ j,σ (L (.inl i))=L (.inl j) := by
      obtain ⟨u,hu⟩ := L.surjective (σ (L (.inl i)))
      cases u with
      | inl j => exact ⟨j,hu.symm⟩
      | inr j =>
        have a := h i
        change (σ (L (.inl i))).val<3 at a
        rw [←hu] at a
        change 3+j.val<3 at a
        omega
    choose f hf using left
    have fi : Function.Injective f := by
      intro i j e
      apply Sum.inl.inj (β:=Fin k)
      exact L.injective (σ.injective (by rw [hf,hf,e]))
    let F := Equiv.ofBijective f (Finite.injective_iff_bijective.mp fi)
    have right (i : Fin k) : ∃ j,σ (L (.inr i))=L (.inr j) := by
      obtain ⟨u,hu⟩ := L.surjective (σ (L (.inr i)))
      cases u with
      | inr j => exact ⟨j,hu.symm⟩
      | inl j =>
        obtain ⟨r,hr⟩ := F.surjective j
        change f r=j at hr
        rw [←hr,←hf] at hu
        exact False.elim (Sum.inl_ne_inr (L.injective (σ.injective hu)))
    choose g hg using right
    have gi : Function.Injective g := by
      intro i j e
      apply Sum.inr.inj (α:=Fin 3)
      exact L.injective (σ.injective (by rw [hg,hg,e]))
    refine ⟨(F,Equiv.ofBijective g (Finite.injective_iff_bijective.mp gi)),mem_univ _,?_⟩
    apply Equiv.ext; intro x
    obtain ⟨u,rfl⟩ := (labels197 k).surjective x
    cases u with
    | inl i => rw [block_left197]; exact (hf i).symm
    | inr i => rw [block_right197]; exact (hg i).symm
  · rintro ⟨g,_,rfl⟩ i
    rw [block_left197]
    exact (g.1 i).isLt

theorem newest_count197 (k : ℕ) : (newest197 k).card=6*k.factorial := by
  rw [newest_blocks197,card_image_of_injective _ blocks_inj197,card_univ]
  simp [Fintype.card_perm,Nat.factorial]

end
end SlabHeat3D.EulerSum
