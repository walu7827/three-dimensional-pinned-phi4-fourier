import SlabHeat3D.M4ReadFour

/-!
# M4: relabelling the three marked slots

The cases of le:gr-read (ii) are stated with the overlapping slots first.
Relabelling the marked slots of a reading `D_I` by a permutation of `Fin 3`
(and its columns with it) keeps the stacked squared norm (`read3_perm_sq`);
three one-leg operators on distinct slots may be applied in any order
(`triple_perm`), so `U(t)^{⊗3}` (`u3_perm`) and an insertion `E_J` with equal
columns (`insJ_perm`) do not depend on the order of the slots.
-/

namespace SlabHeat3D.Tensor
open Function Finset

variable {J : Type*} [Fintype J] [DecidableEq J] {j : ℕ}

theorem legOp_swap (A B : Matrix J J ℝ) {r l : Fin j} (h : r ≠ l) (K : Ten J j) :
    legOp A r (legOp B l K)=legOp B l (legOp A r K) := by
  have := congrArg (fun T : Ten J j →L[ℝ] Ten J j => T K) (legOp_comm A B h)
  simpa using this

theorem perm3_cases (π : Equiv.Perm (Fin 3)) :
    (π 0,π 1,π 2) ∈ [((0:Fin 3),(1:Fin 3),(2:Fin 3)),(0,2,1),(1,0,2),(1,2,0),(2,0,1),(2,1,0)] := by
  revert π; decide

/-- **Three one-leg operators on distinct slots commute.** -/
theorem triple_perm (M : Fin 3 → Matrix J J ℝ) (s : Fin 3 → Fin j) (hs : Injective s)
    (π : Equiv.Perm (Fin 3)) (K : Ten J j) :
    legOp (M (π 0)) (s (π 0)) (legOp (M (π 1)) (s (π 1)) (legOp (M (π 2)) (s (π 2)) K))=
      legOp (M 0) (s 0) (legOp (M 1) (s 1) (legOp (M 2) (s 2) K)) := by
  have n : ∀ a b : Fin 3,a ≠ b → s a ≠ s b := fun a b h => hs.ne h
  have h := perm3_cases π
  simp only [List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at h
  rcases h with ⟨h0,h1,h2⟩|⟨h0,h1,h2⟩|⟨h0,h1,h2⟩|⟨h0,h1,h2⟩|⟨h0,h1,h2⟩|⟨h0,h1,h2⟩ <;>
    rw [h0,h1,h2]
  · rw [legOp_swap _ _ (n 2 1 (by decide))]
  · rw [legOp_swap _ _ (n 1 0 (by decide))]
  · rw [legOp_swap _ _ (n 2 0 (by decide)),legOp_swap _ _ (n 1 0 (by decide))]
  · rw [legOp_swap _ _ (n 2 0 (by decide)),legOp_swap _ _ (n 2 1 (by decide))]
  · rw [legOp_swap _ _ (n 1 0 (by decide)),legOp_swap _ _ (n 2 0 (by decide)),
      legOp_swap _ _ (n 2 1 (by decide))]

theorem u3_perm (s : Fin 3 → Fin j) (hs : Injective s) (π : Equiv.Perm (Fin 3)) (F : Matrix J J ℝ)
    (K : Ten J j) : u3 (s ∘ π) F K=u3 s F K :=
  triple_perm (fun _ => F) s hs π K

/-- An insertion with equal columns does not depend on the order of its slots. -/
theorem insJ_perm {Λ : Type*} [Fintype Λ] (sJ : Fin 3 → Fin j) (hsJ : Injective sJ) (π : Equiv.Perm (Fin 3))
    (d : J) (e : Λ → J → ℝ) (z : Λ → Ten J j) :
    insJ (sJ ∘ π) d (fun _ => e) z=insJ sJ d (fun _ => e) z := by
  unfold insJ
  refine sum_congr rfl fun l _ => ?_
  -- both are `T_{0}T_{1}T_{2}` up to order
  have e1 := triple_perm (fun _ => colMat d (e l)) sJ hsJ (π * Equiv.swap 0 2) (z l)
  have e2 := triple_perm (fun _ => colMat d (e l)) sJ hsJ (Equiv.swap 0 2) (z l)
  simp only [Equiv.Perm.mul_apply,Equiv.swap_apply_left,Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne (show (1:Fin 3) ≠ 0 by decide) (show (1:Fin 3) ≠ 2 by decide)] at e1 e2
  simp only [comp_apply]
  rw [e1,← e2]

/-- An insertion with equal columns in the order `J_0,J_1,J_2` from the outside. -/
theorem insJ_rev {Λ : Type*} [Fintype Λ] (sJ : Fin 3 → Fin j) (hsJ : Injective sJ) (d : J)
    (e : Λ → J → ℝ) (z : Λ → Ten J j) :
    insJ sJ d (fun _ => e) z=∑ l,legOp (colMat d (e l)) (sJ 0) (legOp (colMat d (e l)) (sJ 1)
      (legOp (colMat d (e l)) (sJ 2) (z l))) := by
  unfold insJ
  refine sum_congr rfl fun l _ => ?_
  have e2 := triple_perm (fun _ => colMat d (e l)) sJ hsJ (Equiv.swap 0 2) (z l)
  simp only [Equiv.swap_apply_left,Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne (show (1:Fin 3) ≠ 0 by decide) (show (1:Fin 3) ≠ 2 by decide)] at e2
  exact e2

section relabel
variable (s : Fin 3 → Fin j) (hs : Injective s) (π : Equiv.Perm (Fin 3))

theorem perm_inj (hs : Injective s) (π : Equiv.Perm (Fin 3)) : Injective (s ∘ π) :=
  Injective.comp hs π.injective

theorem mem_range_perm (r : Fin j) : r ∈ Set.range (s ∘ π) ↔ r ∈ Set.range s :=
  ⟨fun ⟨k,h⟩ => ⟨π k,h⟩,fun ⟨k,h⟩ => ⟨π.symm k,by simp [h]⟩⟩

/-- The remaining legs are the same. -/
def restPerm : Rest s ≃ Rest (s ∘ π) :=
  Equiv.subtypeEquivRight fun r => not_congr (mem_range_perm s π r).symm

theorem splitE_perm (y : Fin 3 → J) (ρ : Rest (s ∘ π) → J) :
    (splitE (s ∘ π) (perm_inj s hs π)).symm (y,ρ)=(splitE s hs).symm (y ∘ π.symm,ρ ∘ restPerm s π) := by
  funext r
  by_cases h : r ∈ Set.range s
  · obtain ⟨k,rfl⟩ := h
    have : s k=(s ∘ π) (π.symm k) := by simp
    rw [this,splitE_symm_slot,← this,splitE_symm_slot]
    rfl
  · have h' : r ∉ Set.range (s ∘ π) := fun h' => h ((mem_range_perm s π r).mp h')
    rw [splitE_symm_rest (s ∘ π) (perm_inj s hs π) y ρ ⟨r,h'⟩,splitE_symm_rest s hs _ _ ⟨r,h⟩]
    rfl

theorem read3_perm {ι : Type*} (c : Fin 3 → ι → J → ℝ) (K : Ten J j) (i : ι) (ρ : Rest (s ∘ π) → J) :
    read3 (s ∘ π) (perm_inj s hs π) (fun k => c (π k)) K (i,ρ)=read3 s hs c K (i,ρ ∘ restPerm s π) := by
  simp only [read3,splitE_perm s hs π]
  rw [← (Equiv.arrowCongr π.symm (Equiv.refl J)).sum_comp]
  refine sum_congr rfl fun y _ => ?_
  have h1 : (∏ k,c (π k) i ((Equiv.arrowCongr π.symm (Equiv.refl J)) y k))=∏ k,c k i (y k) := by
    simp only [Equiv.arrowCongr_apply,Equiv.symm_symm,Equiv.refl_apply,comp_apply]
    exact Equiv.prod_comp π (fun k => c k i (y k))
  have h2 : (Equiv.arrowCongr π.symm (Equiv.refl J)) y ∘ π.symm=y := by
    funext k; simp [Equiv.arrowCongr]
  rw [h1,h2]

/-- **Relabelling the marked slots keeps the stacked squared norm.** -/
theorem read3_perm_sq {ι : Type*} [Fintype ι] (c : Fin 3 → ι → J → ℝ) (K : Ten J j) :
    ∑ q : ι × (Rest (s ∘ π) → J),read3 (s ∘ π) (perm_inj s hs π) (fun k => c (π k)) K q^2=
      ∑ q : ι × (Rest s → J),read3 s hs c K q^2 := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  simp only [read3_perm s hs π]
  exact (Equiv.arrowCongr (restPerm s π) (Equiv.refl J)).symm.sum_comp (fun ρ => read3 s hs c K (i,ρ)^2)

end relabel

end SlabHeat3D.Tensor
