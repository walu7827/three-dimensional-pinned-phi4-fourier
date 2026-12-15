import SlabHeat3D.DivFactor
import SlabHeat3D.SpecAmp

/-! # M3, Lemma st-spec: mirror symmetry and the split `W=W^L+W^R`

Paper (proof of Lemma st-spec): "`W_θ` is mirror symmetric; split it
exactly as `W^L+W^R`, sharing each entry in proportion to the two
weights of (st-end), with `W^R` the mirror image of `W^L`. Then
`|W^L_{ij}|≤Ce^{-s(i+j)}`."

The reflected periodization is mirror symmetric (`reflMat_mirror`), hence
so is `G_x(P)^{-1}` (`gInv_mirror`). `splitL` shares each entry with
weight `e^{-σ(i+j)}/(e^{-σ(i+j)}+e^{-σ(2n-i-j)})`; for a mirror symmetric
`W` the two shares add up to `W` (`splitL_add_mirror`). End bounds and
`θ`-Lipschitz bounds in end form become one-sided bounds.
-/

namespace SlabHeat3D
open Finset Real Matrix
noncomputable section

theorem tsum_int_neg (f : ℤ → ℝ) : (∑' m : ℤ,f (-m))=∑' m : ℤ,f m :=
  (Equiv.neg ℤ).tsum_eq f

theorem tsum_int_negsub (f : ℤ → ℝ) : (∑' m : ℤ,f (-m-1))=∑' m : ℤ,f m := by
  have := ((Equiv.neg ℤ).trans (Equiv.subRight (1:ℤ))).tsum_eq f
  simpa using this

/-- **The reflected periodization is mirror symmetric.** -/
theorem reflMat_mirror {N : ℕ} [NeZero N] {c : ℤ → ℝ} (hc : Summable (fun m => |c m|))
    (heven : ∀ m,c (-m)=c m) (i j : Fin N) :
    reflMat c N (Fin.rev i) (Fin.rev j)=reflMat c N i j := by
  have hcs : Summable c := hc.of_abs
  have hN : (2*(N:ℤ)) ≠ 0 := by have := NeZero.ne N; omega
  unfold reflMat
  have ri : ((Fin.rev i : ℕ) : ℤ)=N-1-(i:ℕ) := by
    have := i.isLt; simp only [Fin.val_rev]; omega
  have rj : ((Fin.rev j : ℕ) : ℤ)=N-1-(j:ℕ) := by
    have := j.isLt; simp only [Fin.val_rev]; omega
  simp only [Fin.val_rev] at ri rj ⊢
  rw [Summable.tsum_add (summable_shift hcs _ hN) (summable_shift hcs _ hN),
    Summable.tsum_add (summable_shift hcs _ hN) (summable_shift hcs _ hN)]
  rw [ri,rj]
  congr 1
  · rw [← tsum_int_neg]
    refine tsum_congr fun m => ?_
    rw [← heven]; congr 1; ring
  · rw [← tsum_int_negsub]
    refine tsum_congr fun m => ?_
    rw [← heven]; congr 1; ring

theorem inv_mirror {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (h : ∀ i j,A (Fin.rev i) (Fin.rev j)=A i j)
    (i j : Fin N) : A⁻¹ (Fin.rev i) (Fin.rev j)=A⁻¹ i j := by
  have hs : A.submatrix Fin.revPerm Fin.revPerm=A := by ext x y; exact h x y
  have := Matrix.inv_submatrix_equiv A (Fin.revPerm (n:=N)) Fin.revPerm
  rw [hs] at this
  have h2 := congrFun (congrFun this i) j
  rw [Matrix.submatrix_apply] at h2
  exact h2.symm

theorem gInv_mirror {N : ℕ} [NeZero N] {c : ℤ → ℝ} {K s : ℝ} (hs : 0<s) (hK : 0 ≤ K)
    (hdec : ∀ m,|c m| ≤ K*Real.exp (-s*|(m:ℝ)|)) (ε θ : ℝ) (i j : Fin N) :
    gInv c N ε θ (Fin.rev i) (Fin.rev j)=gInv c N ε θ i j := by
  unfold gInv
  refine inv_mirror (fun i j => ?_) i j
  simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,Fin.rev_inj,
    reflMat_mirror (divKernel_summable hs hK hdec θ) (divKernel_even θ)]

theorem mul_mirror {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℝ} (hA : ∀ i j,A (Fin.rev i) (Fin.rev j)=A i j)
    (hB : ∀ i j,B (Fin.rev i) (Fin.rev j)=B i j) (i j : Fin N) :
    (A*B) (Fin.rev i) (Fin.rev j)=(A*B) i j := by
  rw [Matrix.mul_apply,Matrix.mul_apply,← Equiv.sum_comp Fin.revPerm]
  refine sum_congr rfl fun k _ => ?_
  rw [Fin.revPerm_apply,hA,hB]

/-! ### The split -/

/-- The left weight `e^{-σ(i+j)}/(e^{-σ(i+j)}+e^{-σ(2n-i-j)})`. -/
def leftWt (σ : ℝ) (n : ℕ) (i j : Fin (n+1)) : ℝ := Real.exp (-σ*(((i:ℕ):ℝ)+((j:ℕ):ℝ)))/efm σ n i j

/-- The left share `W^L`. -/
def splitL (σ : ℝ) {n : ℕ} (W : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  fun i j => leftWt σ n i j*W i j

theorem efm_pos (σ : ℝ) (n : ℕ) (i j : Fin (n+1)) : 0<efm σ n i j := by unfold efm; positivity

theorem leftWt_nonneg (σ : ℝ) (n : ℕ) (i j : Fin (n+1)) : 0 ≤ leftWt σ n i j :=
  div_nonneg (Real.exp_pos _).le (efm_pos σ n i j).le

theorem efm_rev (σ : ℝ) (n : ℕ) (i j : Fin (n+1)) : efm σ n (Fin.rev i) (Fin.rev j)=efm σ n i j := by
  unfold efm
  have hi := i.isLt; have hj := j.isLt
  have ri : (((Fin.rev i : ℕ)) : ℝ)=n-(i:ℕ) := by
    simp only [Fin.val_rev]; rw [Nat.cast_sub (by omega)]; push_cast; ring
  have rj : (((Fin.rev j : ℕ)) : ℝ)=n-(j:ℕ) := by
    simp only [Fin.val_rev]; rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [ri,rj,add_comm]; ring_nf

/-- **`W=W^L+W^R`** with `W^R` the mirror image of `W^L`. -/
theorem splitL_add_mirror (σ : ℝ) {n : ℕ} {W : Matrix (Fin (n+1)) (Fin (n+1)) ℝ}
    (hW : ∀ i j,W (Fin.rev i) (Fin.rev j)=W i j) : splitL σ W+mirrorMat (splitL σ W)=W := by
  ext i j
  simp only [Matrix.add_apply,mirrorMat,splitL,hW,leftWt,efm_rev]
  have hi := i.isLt; have hj := j.isLt
  have ri : (((Fin.rev i : ℕ)) : ℝ)=n-(i:ℕ) := by
    simp only [Fin.val_rev]; rw [Nat.cast_sub (by omega)]; push_cast; ring
  have rj : (((Fin.rev j : ℕ)) : ℝ)=n-(j:ℕ) := by
    simp only [Fin.val_rev]; rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [ri,rj]
  have p := efm_pos σ n i j
  unfold efm at p ⊢
  field_simp
  ring_nf

theorem splitL_bound {σ C : ℝ} {n : ℕ} {W : Matrix (Fin (n+1)) (Fin (n+1)) ℝ}
    (hW : ∀ i j,|W i j| ≤ C*efm σ n i j) (i j : Fin (n+1)) :
    |splitL σ W i j| ≤ C*Real.exp (-σ*((((i:ℕ)+(j:ℕ) : ℕ)):ℝ)) := by
  unfold splitL leftWt
  rw [abs_mul,abs_of_nonneg (div_nonneg (Real.exp_pos _).le (efm_pos σ n i j).le)]
  have p := efm_pos σ n i j
  calc _ ≤ Real.exp (-σ*(((i:ℕ):ℝ)+((j:ℕ):ℝ)))/efm σ n i j*(C*efm σ n i j) :=
        mul_le_mul_of_nonneg_left (hW i j) (div_nonneg (Real.exp_pos _).le p.le)
    _ = _ := by push_cast; field_simp

theorem splitL_sub (σ : ℝ) {n : ℕ} (A B : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) :
    splitL σ A-splitL σ B=splitL σ (A-B) := by
  ext i j; simp only [splitL,Matrix.sub_apply]; ring

theorem efm_mono {σ σ' : ℝ} (h : σ' ≤ σ) (n : ℕ) (i j : Fin (n+1)) : efm σ n i j ≤ efm σ' n i j := by
  unfold efm
  have hi := i.isLt; have hj := j.isLt
  have a : (0:ℝ) ≤ ((i:ℕ):ℝ)+(j:ℕ) := by positivity
  have b : (0:ℝ) ≤ 2*(n:ℝ)-(i:ℕ)-(j:ℕ) := by
    have : ((i:ℕ):ℝ) ≤ n := by exact_mod_cast (by omega : (i:ℕ) ≤ n)
    have : ((j:ℕ):ℝ) ≤ n := by exact_mod_cast (by omega : (j:ℕ) ≤ n)
    linarith
  gcongr

end
end SlabHeat3D
