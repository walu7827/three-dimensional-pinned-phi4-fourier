import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin

/-! # M3, Lemma st-spec: the sine-kernel reduction

Paper (stability.tex, proof of Lemma st-spec, first paragraph). With
`s_m(θ)=sin(mθ)/sin θ` and a splitting `W=W^L+W^R`, put for `-1 ≤ i ≤ N`
`(D_θ y)_i=Σ_{k>i} s_{k-i}(W^Ly)_k + Σ_{k < i} s_{i-k}(W^Ry)_k`. If `u` solves
the free recursion and `y=u+εD_θy`, then
`y_{i+1}-2cos θ y_i+y_{i-1}=ε(Wy)_i` for `0 ≤ i < N`, and `y` restricted to
the slab solves `(P-x)y=-εWy`, `x=-2cos θ`, as soon as `y_{-1}=y_0` and
`y_N=y_{N-1}`. Here `P` is the free path matrix on `N` layers (`-1` off
the diagonal, `-1` at the two end diagonal entries).

This is the exact algebra of the reduction; the Neumann series, the
end equations and the counting are separate steps.
-/

namespace SlabHeat3D
open Finset Matrix

noncomputable section

/-- `s_m(θ)=sin(mθ)/sin θ`. -/
def sineKernel (θ : ℝ) (m : ℤ) : ℝ := Real.sin (m*θ)/Real.sin θ

theorem sineKernel_rec (θ : ℝ) (m : ℤ) :
    sineKernel θ (m+1)-2*Real.cos θ*sineKernel θ m+sineKernel θ (m-1)=0 := by
  unfold sineKernel
  have e : Real.sin (((m+1:ℤ):ℝ)*θ)+Real.sin (((m-1:ℤ):ℝ)*θ)=2*Real.cos θ*Real.sin ((m:ℝ)*θ) := by
    push_cast
    rw [add_mul,sub_mul,one_mul,Real.sin_add,Real.sin_sub]; ring
  rw [show Real.sin (((m+1:ℤ):ℝ)*θ)/Real.sin θ-2*Real.cos θ*(Real.sin ((m:ℝ)*θ)/Real.sin θ)+
      Real.sin (((m-1:ℤ):ℝ)*θ)/Real.sin θ=
      (Real.sin (((m+1:ℤ):ℝ)*θ)+Real.sin (((m-1:ℤ):ℝ)*θ)-2*Real.cos θ*Real.sin ((m:ℝ)*θ))/Real.sin θ by ring,
    e,sub_self,zero_div]

theorem sineKernel_one {θ : ℝ} (h : Real.sin θ ≠ 0) : sineKernel θ 1=1 := by
  simp [sineKernel,h]

theorem sineKernel_two {θ : ℝ} (h : Real.sin θ ≠ 0) : sineKernel θ 2=2*Real.cos θ := by
  unfold sineKernel
  rw [show ((2:ℤ):ℝ)*θ=2*θ by push_cast; ring,Real.sin_two_mul]; field_simp

/-- Kernel of the left part: `s_{k-i}` for `k>i`. -/
def leftKernel (θ : ℝ) (k i : ℤ) : ℝ := if i < k then sineKernel θ (k-i) else 0
/-- Kernel of the right part: `s_{i-k}` for `k < i`. -/
def rightKernel (θ : ℝ) (k i : ℤ) : ℝ := if k < i then sineKernel θ (i-k) else 0

theorem leftKernel_diff {θ : ℝ} (h : Real.sin θ ≠ 0) (k i : ℤ) :
    leftKernel θ k (i+1)-2*Real.cos θ*leftKernel θ k i+leftKernel θ k (i-1)=if k=i then 1 else 0 := by
  unfold leftKernel
  rcases (show k < i ∨ k=i ∨ k=i+1 ∨ i+1 < k by omega) with c|c|c|c
  · rw [if_neg (show ¬ i+1 < k by omega),if_neg (show ¬ i < k by omega),if_neg (show ¬ i-1 < k by omega),
      if_neg (show ¬ k=i by omega)]; ring
  · subst c
    rw [if_neg (show ¬ k+1 < k by omega),if_neg (show ¬ k < k by omega),if_pos (show k-1 < k by omega),
      if_pos rfl,show k-(k-1)=1 by ring,sineKernel_one h]; ring
  · subst c
    rw [if_neg (show ¬ i+1 < i+1 by omega),if_pos (show i < i+1 by omega),if_pos (show i-1 < i+1 by omega),
      if_neg (show ¬ i+1=i by omega),show i+1-i=1 by ring,show i+1-(i-1)=2 by ring,
      sineKernel_one h,sineKernel_two h]; ring
  · rw [if_pos c,if_pos (show i < k by omega),if_pos (show i-1 < k by omega),if_neg (show ¬ k=i by omega)]
    have := sineKernel_rec θ (k-i)
    rw [show k-i+1=k-(i-1) by ring,show k-i-1=k-(i+1) by ring] at this
    linarith

theorem rightKernel_diff {θ : ℝ} (h : Real.sin θ ≠ 0) (k i : ℤ) :
    rightKernel θ k (i+1)-2*Real.cos θ*rightKernel θ k i+rightKernel θ k (i-1)=if k=i then 1 else 0 := by
  unfold rightKernel
  rcases (show i < k ∨ k=i ∨ k=i-1 ∨ k < i-1 by omega) with c|c|c|c
  · rw [if_neg (show ¬ k < i+1 by omega),if_neg (show ¬ k < i by omega),if_neg (show ¬ k < i-1 by omega),
      if_neg (show ¬ k=i by omega)]; ring
  · subst c
    rw [if_pos (show k < k+1 by omega),if_neg (show ¬ k < k by omega),if_neg (show ¬ k < k-1 by omega),
      if_pos rfl,show k+1-k=1 by ring,sineKernel_one h]; ring
  · subst c
    rw [if_pos (show i-1 < i+1 by omega),if_pos (show i-1 < i by omega),if_neg (show ¬ i-1 < i-1 by omega),
      if_neg (show ¬ i-1=i by omega),show i-(i-1)=1 by ring,show i+1-(i-1)=2 by ring,
      sineKernel_one h,sineKernel_two h]; ring
  · rw [if_pos (show k < i+1 by omega),if_pos (show k < i by omega),if_pos c,if_neg (show ¬ k=i by omega)]
    have := sineKernel_rec θ (i-k)
    rw [show i-k+1=i+1-k by ring,show i-k-1=i-1-k by ring] at this
    linarith

/-- `(D_θ y)_i` with inputs `a=W^Ly`, `b=W^Ry` on the layers `0 ≤ k < N`. -/
def duhamel (θ : ℝ) (N : ℕ) (a b : ℕ → ℝ) (i : ℤ) : ℝ :=
  ∑ k ∈ range N,(leftKernel θ k i*a k+rightKernel θ k i*b k)

theorem duhamel_diff {θ : ℝ} (h : Real.sin θ ≠ 0) (N : ℕ) (a b : ℕ → ℝ) {i : ℕ} (hi : i < N) :
    duhamel θ N a b ((i:ℤ)+1)-2*Real.cos θ*duhamel θ N a b i+duhamel θ N a b ((i:ℤ)-1)=a i+b i := by
  unfold duhamel
  rw [mul_sum,← sum_sub_distrib,← sum_add_distrib]
  have e (k : ℕ) : leftKernel θ k ((i:ℤ)+1)*a k+rightKernel θ k ((i:ℤ)+1)*b k-
      2*Real.cos θ*(leftKernel θ k i*a k+rightKernel θ k i*b k)+
      (leftKernel θ k ((i:ℤ)-1)*a k+rightKernel θ k ((i:ℤ)-1)*b k)=
      (if k=i then a k+b k else 0) := by
    have l := leftKernel_diff h k i
    have r := rightKernel_diff h k i
    have : ((k:ℤ)=i) ↔ k=i := Int.ofNat_inj
    by_cases c : k=i
    · rw [if_pos (this.mpr c)] at l r; rw [if_pos c]
      linear_combination a k*l+b k*r
    · rw [if_neg (fun q => c (this.mp q))] at l r; rw [if_neg c]
      linear_combination a k*l+b k*r
  rw [sum_congr rfl (fun k _ => e k),sum_ite_eq' (range N) i,if_pos (mem_range.mpr hi)]

/-- The free path matrix on `N` layers. -/
def pathMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ := fun i j =>
  (if (i:ℕ)+1=j then -1 else 0)+(if (j:ℕ)+1=i then -1 else 0)+
    (if (i:ℕ)=j ∧ (i:ℕ)=0 then -1 else 0)+(if (i:ℕ)=j ∧ (i:ℕ)+1=N then -1 else 0)

/-- The slab vector of a sequence. -/
def slabVec (N : ℕ) (y : ℤ → ℝ) : Fin N → ℝ := fun j => y (j:ℕ)

theorem pathMatrix_mulVec {N : ℕ} (y : ℤ → ℝ) (hl : y (-1)=y 0) (hr : y N=y ((N:ℤ)-1)) (i : Fin N) :
    (pathMatrix N *ᵥ slabVec N y) i=-y ((i:ℤ)-1)-y ((i:ℤ)+1) := by
  simp only [Matrix.mulVec,dotProduct,pathMatrix,slabVec,add_mul,sum_add_distrib,ite_mul,neg_one_mul,
    zero_mul]
  rw [Fin.sum_univ_eq_sum_range (fun j => if (i:ℕ)+1=j then -y j else 0) N,
    Fin.sum_univ_eq_sum_range (fun j => if j+1=(i:ℕ) then -y j else 0) N,
    Fin.sum_univ_eq_sum_range (fun j => if (i:ℕ)=j ∧ (i:ℕ)=0 then -y j else 0) N,
    Fin.sum_univ_eq_sum_range (fun j => if (i:ℕ)=j ∧ (i:ℕ)+1=N then -y j else 0) N]
  have hi := i.isLt
  have s1 : (∑ j ∈ range N,if (i:ℕ)+1=j then -y j else 0)=if (i:ℕ)+1 < N then -y ((i:ℤ)+1) else 0 := by
    rw [sum_ite_eq (range N) ((i:ℕ)+1) (fun j => -y j)]; simp [mem_range]
  have s2 : (∑ j ∈ range N,if j+1=(i:ℕ) then -y j else 0)=if 0 < (i:ℕ) then -y ((i:ℤ)-1) else 0 := by
    rcases Nat.eq_zero_or_pos (i:ℕ) with c|c
    · rw [c]; simp
    · obtain ⟨m,hm⟩ : ∃ m,(i:ℕ)=m+1 := ⟨(i:ℕ)-1,by omega⟩
      rw [hm,if_pos (Nat.succ_pos m)]
      simp_rw [Nat.add_right_cancel_iff]
      rw [sum_ite_eq' (range N) m (fun j => -y j),if_pos (mem_range.mpr (by omega))]
      push_cast; ring_nf
  have s3 : (∑ j ∈ range N,if (i:ℕ)=j ∧ (i:ℕ)=0 then -y j else 0)=if (i:ℕ)=0 then -y (i:ℕ) else 0 := by
    by_cases c : (i:ℕ)=0
    · simp only [c,and_true,if_true]; rw [sum_ite_eq (range N) 0 (fun j => -y j)]; simp [mem_range]; omega
    · simp [c]
  have s4 : (∑ j ∈ range N,if (i:ℕ)=j ∧ (i:ℕ)+1=N then -y j else 0)=if (i:ℕ)+1=N then -y (i:ℕ) else 0 := by
    by_cases c : (i:ℕ)+1=N
    · simp only [c,and_true,if_true]; rw [sum_ite_eq (range N) (i:ℕ) (fun j => -y j)]; simp [mem_range,hi]
    · simp [c]
  rw [s1,s2,s3,s4]
  by_cases a : (i:ℕ)+1 < N <;> by_cases b : 0 < (i:ℕ)
  · rw [if_pos a,if_pos b,if_neg (by omega),if_neg (by omega)]; ring
  · rw [if_pos a,if_neg b,if_pos (by omega),if_neg (by omega)]
    have : (i:ℕ)=0 := by omega
    rw [this] at *; push_cast; rw [hl]; ring
  · rw [if_neg a,if_pos b,if_neg (by omega),if_pos (by omega)]
    have : (i:ℤ)+1=N := by omega
    rw [this,hr,show ((i:ℕ):ℤ)=(N:ℤ)-1 by omega]; ring
  · have h0 : (i:ℕ)=0 := by omega
    have h1 : N=1 := by omega
    rw [if_neg a,if_neg b,if_pos h0,if_pos (by omega)]
    subst h1
    rw [h0] at *; push_cast at *; rw [hl,hr]; ring

/-- **The reduction of Lemma st-spec.** If `u` solves the free recursion
and `y=u+εD_θy` on `-1 ≤ i ≤ N`, then `y` solves the inhomogeneous
recursion `y_{i+1}-2cos θ y_i+y_{i-1}=ε(Wy)_i` in the slab, and with the two
end conditions the slab vector solves `(P-x)y=-εWy`, `x=-2cos θ`. -/
theorem sine_reduction {θ ε : ℝ} (h : Real.sin θ ≠ 0) {N : ℕ} (WL WR : Matrix (Fin N) (Fin N) ℝ)
    (u y : ℤ → ℝ) (hu : ∀ i : ℤ,u (i+1)-2*Real.cos θ*u i+u (i-1)=0)
    (hy : ∀ i : ℤ,-1 ≤ i → i ≤ N → y i=u i+ε*duhamel θ N
      (fun k => if hk : k < N then (WL *ᵥ slabVec N y) ⟨k,hk⟩ else 0)
      (fun k => if hk : k < N then (WR *ᵥ slabVec N y) ⟨k,hk⟩ else 0) i) :
    (∀ i : Fin N,y ((i:ℤ)+1)-2*Real.cos θ*y i+y ((i:ℤ)-1)=ε*((WL+WR) *ᵥ slabVec N y) i) ∧
    (y (-1)=y 0 → y N=y ((N:ℤ)-1) →
      (pathMatrix N-(-2*Real.cos θ) • (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ slabVec N y=
        -(ε • ((WL+WR) *ᵥ slabVec N y))) := by
  have hrec (i : Fin N) : y ((i:ℤ)+1)-2*Real.cos θ*y i+y ((i:ℤ)-1)=ε*((WL+WR) *ᵥ slabVec N y) i := by
    have hi := i.isLt
    rw [hy _ (by omega) (by omega),hy _ (by omega) (by omega),hy _ (by omega) (by omega)]
    have d := duhamel_diff h N (fun k => if hk : k < N then (WL *ᵥ slabVec N y) ⟨k,hk⟩ else 0)
      (fun k => if hk : k < N then (WR *ᵥ slabVec N y) ⟨k,hk⟩ else 0) hi
    have hu' := hu i
    simp only [dif_pos hi,Fin.eta] at d
    rw [Matrix.add_mulVec,Pi.add_apply]
    linear_combination hu'+ε*d
  refine ⟨hrec,fun hl hr => ?_⟩
  funext i
  rw [Matrix.sub_mulVec,Pi.sub_apply,pathMatrix_mulVec y hl hr i,Matrix.smul_mulVec,Matrix.one_mulVec,
    Pi.smul_apply,smul_eq_mul,Pi.neg_apply,Pi.smul_apply,smul_eq_mul]
  have := hrec i
  simp only [slabVec] at this ⊢
  linarith

end
end SlabHeat3D
