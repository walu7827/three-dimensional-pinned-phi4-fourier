import SlabHeat3D.M4Tensor

/-!
# M4: three marked slots of a degree-`j` tensor and the three-leg reading

growing.tex, §The three-leg weak test: "For three marked slots `I` of a
degree-`j` tensor, each read by a position or momentum column at the sites
`i,i+d_1,i+d_2` (offsets arbitrary, transversely periodic, zero outside the
slab), stack the result over `i` and the remaining legs."

`splitE s` separates the labels of the marked slots `s : Fin 3 ↪ Fin j` from
those of the remaining legs, and `read3 s c K (i,ρ)` is the reading of `K`
with the columns `c k i` on slot `s k`, stacked over the output site `i` and
the remaining labels `ρ`. `read3_legOp` moves a one-leg operator on a marked
slot onto its column (as the transpose).
-/

namespace SlabHeat3D.Tensor
open Function Finset

variable {J : Type*} [Fintype J] [DecidableEq J] {j : ℕ}

/-- The remaining legs. -/
abbrev Rest (s : Fin 3 → Fin j) := {r : Fin j // r ∉ Set.range s}

/-- Labels of the marked slots and of the remaining legs. -/
noncomputable def splitE (s : Fin 3 → Fin j) (hs : Injective s) :
    (Fin j → J) ≃ (Fin 3 → J) × (Rest s → J) :=
  (Equiv.piEquivPiSubtypeProd (fun r => r ∈ Set.range s) (fun _ => J)).trans
    (Equiv.prodCongr (Equiv.arrowCongr (Equiv.ofInjective s hs).symm (Equiv.refl J)) (Equiv.refl _))

variable (s : Fin 3 → Fin j) (hs : Injective s)

theorem splitE_symm_slot (y : Fin 3 → J) (ρ : Rest s → J) (k : Fin 3) :
    (splitE s hs).symm (y,ρ) (s k)=y k := by
  simp only [splitE,Equiv.symm_trans_apply,Equiv.prodCongr_symm,Equiv.prodCongr_apply,Prod.map,
    Equiv.arrowCongr_symm,Equiv.symm_symm,Equiv.refl_symm,Equiv.piEquivPiSubtypeProd_symm_apply]
  rw [dif_pos ⟨k,rfl⟩]
  simp only [Equiv.arrowCongr_apply,Equiv.refl_apply,comp_apply]
  congr 1
  apply hs
  exact (Equiv.apply_ofInjective_symm hs ⟨s k,⟨k,rfl⟩⟩)

theorem splitE_symm_rest (y : Fin 3 → J) (ρ : Rest s → J) (r : Rest s) :
    (splitE s hs).symm (y,ρ) r.1=ρ r := by
  simp only [splitE,Equiv.symm_trans_apply,Equiv.prodCongr_symm,Equiv.prodCongr_apply,Prod.map,
    Equiv.arrowCongr_symm,Equiv.symm_symm,Equiv.refl_symm,Equiv.piEquivPiSubtypeProd_symm_apply]
  rw [dif_neg r.2]; rfl

theorem splitE_symm_update (y : Fin 3 → J) (ρ : Rest s → J) (k : Fin 3) (x : J) :
    update ((splitE s hs).symm (y,ρ)) (s k) x=(splitE s hs).symm (update y k x,ρ) := by
  ext r
  by_cases h : r ∈ Set.range s
  · obtain ⟨k',rfl⟩ := h
    rw [splitE_symm_slot s hs]
    by_cases hk : k'=k
    · subst hk; simp
    · rw [update_of_ne (hs.ne hk),update_of_ne hk,splitE_symm_slot s hs]
  · have hr : r ≠ s k := fun e => h ⟨k,e.symm⟩
    rw [update_of_ne hr]
    exact (splitE_symm_rest s hs y ρ ⟨r,h⟩).trans (splitE_symm_rest s hs _ ρ ⟨r,h⟩).symm

/-- Sums over tensor labels, with the marked slots split off. -/
theorem sum_splitE (f : (Fin j → J) → ℝ) :
    ∑ a,f a=∑ ρ : Rest s → J,∑ y : Fin 3 → J,f ((splitE s hs).symm (y,ρ)) := by
  rw [← (splitE s hs).symm.sum_comp,Fintype.sum_prod_type,sum_comm]

/-- **The three-leg reading** `D_I`, stacked over the output site and the
remaining legs. -/
noncomputable def read3 {ι : Type*} (c : Fin 3 → ι → J → ℝ) (K : Ten J j) (p : ι × (Rest s → J)) : ℝ :=
  ∑ y : Fin 3 → J,(∏ k,c k p.1 (y k))*K.ofLp ((splitE s hs).symm (y,p.2))

/-- Columns with the `k`-th one replaced. -/
def setCol {ι : Type*} (c : Fin 3 → ι → J → ℝ) (k : Fin 3) (d : ι → J → ℝ) : Fin 3 → ι → J → ℝ :=
  fun k' => if k'=k then d else c k'

/-- **A one-leg operator on a marked slot moves onto its column**:
`D_I(M_{s_k}K)=D_I'K` with the `k`-th column replaced by `Mᵀc_k`. -/
theorem read3_legOp {ι : Type*} (c : Fin 3 → ι → J → ℝ) (M : Matrix J J ℝ) (k : Fin 3) (K : Ten J j)
    (p : ι × (Rest s → J)) :
    read3 s hs c (legOp M (s k) K) p=read3 s hs (setCol c k fun i => M.transpose.mulVec (c k i)) K p := by
  obtain ⟨i,ρ⟩ := p
  simp only [read3,legOp_apply,splitE_symm_slot,splitE_symm_update]
  rw [sum_split k,sum_split k]
  refine sum_congr rfl fun τ _ => ?_
  have hp : ∀ (d : Fin 3 → ι → J → ℝ) (x : J),
      ∏ k',d k' i ((Equiv.piSplitAt k (fun _ => J)).symm (x,τ) k')=
        d k i x*∏ k' : {k' // k' ≠ k},d k'.1 i (τ k') := by
    intro d x
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ k,split_symm_apply]
    congr 1
    refine Finset.prod_congr rfl fun k' _ => ?_
    simp [Equiv.piSplitAt,k'.2]
  have hrest : ∏ k' : {k' // k' ≠ k},setCol c k (fun i => M.transpose.mulVec (c k i)) k'.1 i (τ k')=
      ∏ k' : {k' // k' ≠ k},c k'.1 i (τ k') :=
    Finset.prod_congr rfl fun k' _ => by simp [setCol,k'.2]
  simp only [hp,hrest,split_symm_apply,split_symm_update]
  simp only [setCol,if_pos rfl,if_true,↓reduceIte,Matrix.mulVec,dotProduct,Matrix.transpose_apply,mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun x' _ => by ring

/-- **Propagation on the three marked slots** moves onto the three columns. -/
theorem read3_three {ι : Type*} (c : Fin 3 → ι → J → ℝ) (M : Fin 3 → Matrix J J ℝ) (K : Ten J j)
    (p : ι × (Rest s → J)) :
    read3 s hs c (legOp (M 0) (s 0) (legOp (M 1) (s 1) (legOp (M 2) (s 2) K))) p=
      read3 s hs (fun k i => (M k).transpose.mulVec (c k i)) K p := by
  rw [read3_legOp,read3_legOp,read3_legOp]
  congr 1
  funext k i
  fin_cases k <;> simp [setCol]

/-- The squared norm of the stacked reading, by remaining labels. -/
theorem read3_sq {ι : Type*} [Fintype ι] (c : Fin 3 → ι → J → ℝ) (K : Ten J j) :
    ∑ p : ι × (Rest s → J),read3 s hs c K p^2=
      ∑ ρ : Rest s → J,∑ i,(∑ y : Fin 3 → J,(∏ k,c k i (y k))*K.ofLp ((splitE s hs).symm (y,ρ)))^2 := by
  rw [Fintype.sum_prod_type,sum_comm]; rfl

/-- The squared norm of a tensor, by remaining labels. -/
theorem norm_sq_splitE (K : Ten J j) :
    ‖K‖^2=∑ ρ : Rest s → J,∑ y : Fin 3 → J,K.ofLp ((splitE s hs).symm (y,ρ))^2 := by
  rw [EuclideanSpace.norm_sq_eq,sum_splitE s hs]
  simp [sq_abs]

end SlabHeat3D.Tensor
