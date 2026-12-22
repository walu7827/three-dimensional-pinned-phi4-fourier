import SlabHeat3D.M4WeakRead
import SlabHeat3D.GradeReversal

/-!
# M4: the three-leg readings under momentum reversal

growing.tex, le:gr-weak: "The same holds for `Θx`" and, in its proof,
"after applying `Θ`, which preserves the degrees and the three-leg readings".

On tensors `Θ` multiplies a label by the product of the momentum signs of its
legs (`revT`, the real form of `reverseTensor`). A position or momentum column
lies in one block, so on a marked slot the sign moves onto the column as a
fixed `±1`, and on a remaining leg it is a sign of the stacked output
(`read3_revT`). Hence every reading keeps its norm (`norm_readL_revT`) and
`d_j(Θx)=d_j(x)` (`dRead_revT`).
-/

namespace SlabHeat3D.Tensor
open Function Finset

variable {J : Type*} [Fintype J] [DecidableEq J] {j : ℕ}

/-- Multiplication of each label by the product of the signs of its legs. -/
noncomputable def revT (σ : J → ℝ) (K : Ten J j) : Ten J j :=
  WithLp.toLp 2 fun t => (∏ r,σ (t r))*K.ofLp t

variable (s : Fin 3 → Fin j) (hs : Injective s)

theorem prod_splitE (f : J → ℝ) (y : Fin 3 → J) (ρ : Rest s → J) :
    ∏ r,f ((splitE s hs).symm (y,ρ) r)=(∏ k,f (y k))*∏ r : Rest s,f (ρ r) := by
  classical
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun r => r ∈ Set.range s)]
  congr 1
  · have h := Fintype.prod_bijective (fun k => (⟨s k,k,rfl⟩ : {r : Fin j // r ∈ Set.range s}))
      ⟨fun a b e => hs (congrArg Subtype.val e),fun ⟨r,k,hk⟩ => ⟨k,Subtype.ext hk⟩⟩
      (fun k => f (y k)) (fun i => f ((splitE s hs).symm (y,ρ) i.1))
      (fun k => by show f (y k)=f ((splitE s hs).symm (y,ρ) (s k)); rw [splitE_symm_slot s hs])
    convert h.symm using 2
    congr 1
    exact Subsingleton.elim _ _
  · exact Fintype.prod_congr _ _ fun r => by rw [splitE_symm_rest s hs]

/-- **A reading of `ΘK`**: the marked signs move onto the columns. -/
theorem read3_revT {ι : Type*} (σ : J → ℝ) (c : Fin 3 → ι → J → ℝ) (lam : Fin 3 → ℝ)
    (hc : ∀ k i u,c k i u*σ u=lam k*c k i u) (K : Ten J j) (p : ι × (Rest s → J)) :
    read3 s hs c (revT σ K) p=(∏ k,lam k)*(∏ r : Rest s,σ (p.2 r))*read3 s hs c K p := by
  unfold read3 revT
  simp only [WithLp.ofLp_toLp,prod_splitE s hs σ]
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  have e : (∏ k,c k p.1 (y k))*∏ k,σ (y k)=(∏ k,lam k)*∏ k,c k p.1 (y k) := by
    rw [← prod_mul_distrib,← prod_mul_distrib]
    exact prod_congr rfl fun k _ => by rw [hc]
  calc (∏ k,c k p.1 (y k))*((∏ k,σ (y k))*(∏ r : Rest s,σ (p.2 r))*K.ofLp ((splitE s hs).symm (y,p.2)))
      = ((∏ k,c k p.1 (y k))*∏ k,σ (y k))*(∏ r : Rest s,σ (p.2 r))*K.ofLp ((splitE s hs).symm (y,p.2)) := by
        ring
    _ = _ := by rw [e]; ring

theorem norm_readL_revT {ι : Type*} [Fintype ι] (σ : J → ℝ) (hσ : ∀ u,σ u^2=1) (c : Fin 3 → ι → J → ℝ)
    (lam : Fin 3 → ℝ) (hl : ∀ k,lam k^2=1) (hc : ∀ k i u,c k i u*σ u=lam k*c k i u) (K : Ten J j) :
    ‖readL s hs c (revT σ K)‖=‖readL s hs c K‖ := by
  have h2 : ‖readL s hs c (revT σ K)‖^2=‖readL s hs c K‖^2 := by
    rw [norm_readL_sq,norm_readL_sq]
    refine sum_congr rfl fun p _ => ?_
    rw [read3_revT s hs σ c lam hc,mul_pow,mul_pow,← prod_pow,← prod_pow]
    simp only [hl,hσ,prod_const_one,one_mul]
  have := congrArg Real.sqrt h2
  rwa [Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _)] at this

end SlabHeat3D.Tensor

namespace SlabHeat3D
open Function Finset Tensor

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

theorem momentumSign_sq (u : J) : momentumSign u^2=1 := by cases u <;> simp [momentumSign]

theorem offCol_sign (B : Matrix I I ℝ) (p : Bool) (τ : I → Option I) (i : I) (u : J) :
    offCol B p τ i u*momentumSign u=(if p then -1 else 1)*offCol B p τ i u := by
  unfold offCol
  rcases τ i with _ | l
  · simp
  · cases p <;> cases u <;> simp [siteReadingRow,chartEntry,momentumSign] <;> split_ifs <;> simp

/-- **`d_j(Θx)=d_j(x)`.** -/
theorem dRead_revT (B : Matrix I I ℝ) {j : ℕ} (K : Ten J j) : dRead B (revT momentumSign K)=dRead B K := by
  classical
  unfold dRead
  congr 1
  funext q
  split_ifs with hq
  · exact norm_readL_revT q.1 hq.1 momentumSign momentumSign_sq _ (fun k => if q.2.1 k then -1 else 1)
      (fun k => by dsimp only; split_ifs <;> norm_num) (fun k i u => offCol_sign B _ _ i u) K
  · rfl

end SlabHeat3D
