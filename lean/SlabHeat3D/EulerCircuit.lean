import SlabHeat3D.EulerExcursion
namespace SlabHeat3D
namespace EulerSum
open Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {V E I : Type*} [DecidableEq V] [DecidableEq E]

variable [Fintype E] {a b : E → V}

/-- Maximize the number of used edges, keeping even degrees in the
complement. Any unused edge incident to the trail supplies an excursion. -/
theorem circuit (even : AllEven a b univ) (conn : Connected a b) (r : V) :
    ∃ l,Trail a b r l r univ ∧ ∀ v,v ∈ vertices r l := by
  classical
  let ok := fun s : Finset E => (∃ l,Trail a b r l r s) ∧ AllEven a b (univ \ s)
  let choices := univ.filter ok
  have m : (∅ : Finset E) ∈ choices :=
    mem_filter.mpr ⟨mem_univ _,⟨[],.stop r⟩,by simpa using even⟩
  obtain ⟨s,h,maximal⟩ := exists_max_image choices Finset.card ⟨_,m⟩
  obtain ⟨⟨l,t⟩,q⟩ := (mem_filter.mp h).2
  have used {e : E} {x y : V} (v : x ∈ vertices r l) (j : Joins a b e x y) : e ∈ s := by
    by_contra n
    obtain ⟨k,u,bk,sub,ev,eu⟩ := excursion q (mem_sdiff.mpr ⟨mem_univ _,n⟩) j
    have d : Disjoint s u := disjoint_left.mpr fun _ g f => (mem_sdiff.mp (sub f)).2 g
    have z : s ∪ u ∈ choices := by
      refine mem_filter.mpr ⟨mem_univ _,t.splice v bk d,?_⟩
      have w : (univ : Finset E) \ (s ∪ u)=(univ \ s) \ u := by
        ext i
        simp only [mem_sdiff,mem_union]
        tauto
      rwa [w]
    exact (not_lt_of_ge (maximal _ z)) (card_lt_card
      ((ssubset_iff_of_subset subset_union_left).mpr ⟨e,mem_union_right _ eu,n⟩))
  have all : ∀ v,v ∈ vertices r l := by
    apply conn _ ⟨r,mem_insert_self ..⟩
    intro e
    exact ⟨fun v => (t.ends_mem e (used v (.inl ⟨rfl,rfl⟩))).2,
      fun v => (t.ends_mem e (used v (.inr ⟨rfl,rfl⟩))).1⟩
  have e : s=univ := eq_univ_of_forall fun i => used (all (a i)) (.inl ⟨rfl,rfl⟩)
  exact ⟨l,e ▸ t,all⟩

end
end EulerSum
end SlabHeat3D
