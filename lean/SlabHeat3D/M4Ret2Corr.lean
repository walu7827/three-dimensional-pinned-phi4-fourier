import SlabHeat3D.M4Ret2TenS

/-!
# M4, le:dir-return second line: the commutator part and the energy correction `K/n`

directional.tex (P2) and pr:dir-energy. The second line of le:dir-return keeps the exact commutator
`b_0∑_h⟨S_{≠h}[J,K]_h⟩_Z`, which is `O(1)` and not small. Along `Z'=n𝖢Z` it is the derivative of the
correction `\frac{b_0}n∑_h⟨S_{≠h}K_h⟩_Z` up to the generator perturbation and the cross terms with
`D_BS` on the other legs (`corr_drift`): this is the deviation already recorded for the first line,
the correction `H/n` in the weight.
-/

namespace SlabHeat3D
open Finset Matrix Function Tensor

variable {J : Type*} [Fintype J] [DecidableEq J] {j : ℕ}

/-- **The generator on the correction**: with `X=S_{≠h}K_h`,
`⟨X𝖢Z,Z⟩+⟨XZ,𝖢Z⟩=⟨S_{≠h}(B^TK+KB)_h⟩_Z+∑_{r≠h}⟨K_hS_{≠h,r}(B^TS+SB)_r⟩_Z`. -/
theorem corr_drift (S K B : Matrix J J ℝ) (h : Fin j) (Z : Ten J j) :
    inner ℝ (prodOp (update (fun _ => S) h K) (cSum B Z)) Z+inner ℝ (prodOp (update (fun _ => S) h K) Z) (cSum B Z)=
      wLeg S h (Bᵀ*K+K*B) Z+∑ r ∈ univ.erase h,
        inner ℝ (prodOp (update (update (fun _ => S) h K) r 1) (legOp (Bᵀ*S+S*B) r Z)) Z := by
  rw [drift_tensor,← add_sum_erase _ _ (mem_univ h)]
  congr 1
  · simp only [update_self,update_idem]; rfl
  · refine sum_congr rfl fun r hr => ?_
    rw [update_of_ne (ne_of_mem_erase hr)]

/-- With the generator split `B=J+P` and `J^T=-J`: `B^TK+KB=-[J,K]+(P^TK+KP)`. -/
theorem drift_splitJ {J' P K : Matrix J J ℝ} (hJ : J'ᵀ=-J') :
    (J'+P)ᵀ*K+K*(J'+P)=-(J'*K-K*J')+(Pᵀ*K+K*P) := by
  rw [transpose_add,hJ]; noncomm_ring

end SlabHeat3D
