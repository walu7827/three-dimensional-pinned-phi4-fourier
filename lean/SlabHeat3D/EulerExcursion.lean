import SlabHeat3D.EulerTrail
namespace SlabHeat3D
namespace EulerSum
open Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {V E I : Type*} [DecidableEq V] [DecidableEq E]

variable {a b : E → V} {x y : V} {s : Finset E} {e : E}

private def EndsOdd (a b : E → V) (s : Finset E) (x y : V) :=
  ∀ v,Even (degree a b s v+(if x=v then 1 else 0)+(if y=v then 1 else 0))

private theorem drop_edge (h : EndsOdd a b s x y) (m : e ∈ s) {z : V}
    (j : Joins a b e x z) : EndsOdd a b (s.erase e) z y := by
  intro v
  have d : degree a b (s.erase e) v+
      ((if a e=v then 1 else 0)+(if b e=v then 1 else 0))=degree a b s v :=
    sum_erase_add _ _ m
  have p := h v
  rw [←d,Nat.even_iff] at p
  rw [Nat.even_iff]
  rcases j with ⟨f,g⟩|⟨f,g⟩ <;> rw [f,g] at p <;> omega

omit [DecidableEq E] in
private theorem next_edge (h : EndsOdd a b s x y) (ne : x≠y) :
    ∃ e ∈ s,∃ z,Joins a b e x z := by
  by_contra! q
  have d : degree a b s x=0 := by
    apply sum_eq_zero
    intro e m
    have f : a e≠x := fun z => q e m (b e) (.inl ⟨z,rfl⟩)
    have g : b e≠x := fun z => q e m (a e) (.inr ⟨rfl,z⟩)
    simp [f,g]
  simpa [d,Ne.symm ne] using h x

private theorem take_edge (m : e ∈ s) {z : V} (j : Joins a b e x z)
    (r : ∃ l t,Trail a b z l y t ∧ t ⊆ s.erase e ∧ AllEven a b (s.erase e \ t)) :
    ∃ l t,Trail a b x l y t ∧ t ⊆ s ∧ AllEven a b (s \ t) ∧ e ∈ t := by
  obtain ⟨l,t,u,k,v⟩ := r
  have n : e ∉ t := fun h => (mem_erase.mp (k h)).1 rfl
  refine ⟨_,insert e t,.step j n u,insert_subset m (k.trans (erase_subset _ _)),?_,mem_insert_self ..⟩
  have d : s \ insert e t=s.erase e \ t := by
    ext i
    simp only [mem_sdiff,mem_insert,mem_erase]
    tauto
  rwa [d]

private theorem finish (h : EndsOdd a b s x y) :
    ∃ l t,Trail a b x l y t ∧ t ⊆ s ∧ AllEven a b (s \ t) := by
  induction s using Finset.strongInductionOn generalizing x with
  | _ s ih =>
    by_cases d : x=y
    · subst y
      refine ⟨[],∅,.stop _,empty_subset _,?_⟩
      rw [sdiff_empty]
      intro v
      have p := h v
      rw [Nat.even_iff] at p ⊢
      omega
    obtain ⟨e,m,z,j⟩ := next_edge h d
    obtain ⟨l,t,u,k,v,_⟩ := take_edge m j
      (ih _ (erase_ssubset m) (drop_edge h m j))
    exact ⟨l,t,u,k,v⟩

/-- Follow an unused edge until returning to the starting vertex.
The unused edges still have even degree at every vertex. -/
theorem excursion (h : AllEven a b s) (m : e ∈ s) (j : Joins a b e x y) :
    ∃ l t,Trail a b x l x t ∧ t ⊆ s ∧ AllEven a b (s \ t) ∧ e ∈ t := by
  have p : EndsOdd a b s x x := by
    intro v
    have d := h v
    rw [Nat.even_iff] at d ⊢
    omega
  exact take_edge m j (finish (drop_edge p m j))

end
end EulerSum
end SlabHeat3D
