import SlabHeat3D.M4SelOff
import SlabHeat3D.M4TwoProp
import SlabHeat3D.M4GrV

/-!
# M4: the selected drift on two new legs is a three-leg reading of the test

growing.tex, proof of le:gr-identities (two new legs): with the inserted columns `e_k(l)` at the
slots `J` and the pair `𝖣_{rl}=∑_i(a_ia_i^T)_r(a_ia_i^T)_l` on two of them,
`⟨h,𝖣E_Jz⟩=∑_{l,i}(a_i·e_0(l))(a_i·e_1(l))⟨ζ_l,D_{(a_i,a_i,e_2(l))}h⟩`, with `ζ_l` the entries of
`z_l` at the reference label (`pair_new_read`). The third column is linear (`read3_col2_sum`).
-/

namespace SlabHeat3D.Tensor
open Function Finset FiniteMin Matrix
open scoped InnerProductSpace

variable {J : Type*} [Fintype J] [DecidableEq J] {j : ℕ}
variable {Λ : Type*} [Fintype Λ] (sJ : Fin 3 → Fin j) (hsJ : Injective sJ)

/-- **`E_J^*` as stacked readings**: `⟨E_Jz,Y⟩=∑_{l,ρ}z_l(d,ρ)(D_eY)(l,ρ)`. -/
theorem inner_insJ_read (d : J) (e : Fin 3 → Λ → J → ℝ) (z : Λ → Ten J j) (Y : Ten J j) :
    ⟪insJ sJ d e z, Y⟫_ℝ=∑ l,∑ ρ : Rest sJ → J,(z l).ofLp ((splitE sJ hsJ).symm (fun _ => d,ρ))*
      read3 sJ hsJ e Y (l,ρ) := by
  rw [inner_insJ]
  refine sum_congr rfl fun l _ => ?_
  rw [PiLp.inner_apply]
  rw [sum_splitE sJ hsJ]
  refine sum_congr rfl fun ρ _ => ?_
  simp only [qRead_apply sJ hsJ]
  have e1 : ∀ y : Fin 3 → J,(∏ k,if y k=d then (1:ℝ) else 0)=if y=fun _ => d then 1 else 0 := by
    intro y
    by_cases h : y=fun _ => d
    · subst h; simp
    · obtain ⟨k,hk⟩ : ∃ k,y k ≠ d := by
        by_contra hc; push Not at hc; exact h (funext hc)
      rw [if_neg h]
      exact Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk)
  simp only [e1,ite_mul,one_mul,zero_mul]
  simp only [real_inner_eq_re_inner,RCLike.inner_apply,conj_trivial,RCLike.re_to_real,ite_mul,zero_mul,
    sum_ite_eq',mem_univ,if_true]
  ring

omit [DecidableEq J] in
theorem read3_sum_K {ι κ : Type*} (c : Fin 3 → ι → J → ℝ) (S : Finset κ) (K : κ → Ten J j)
    (p : ι × (Rest sJ → J)) : read3 sJ hsJ c (∑ x ∈ S,K x) p=∑ x ∈ S,read3 sJ hsJ c (K x) p := by
  simp only [read3,WithLp.ofLp_sum,Finset.sum_apply,mul_sum]
  exact sum_comm

theorem qm_mulVec (v w : J → ℝ) : (qm v).transpose.mulVec w=(v ⬝ᵥ w) • v := by
  rw [qm_transpose]; funext c
  simp only [qm,Matrix.mulVec,dotProduct,Pi.smul_apply,smul_eq_mul,sum_mul]
  exact sum_congr rfl fun x _ => by ring

/-- **The pair on two marked slots moves onto the columns.** -/
theorem read3_pairD {ι I : Type*} [Fintype I] (a : I → J → ℝ) (e : Fin 3 → ι → J → ℝ) (K : Ten J j)
    (l : ι) (ρ : Rest sJ → J) :
    read3 sJ hsJ e (pairD a (sJ 0) (sJ 1) K) (l,ρ)=
      ∑ i,((a i ⬝ᵥ e 0 l)*(a i ⬝ᵥ e 1 l))*
        read3 sJ hsJ (fun k (_ : Unit) => ![a i,a i,e 2 l] k) K ((),ρ) := by
  simp only [pairD,ContinuousLinearMap.sum_apply,ContinuousLinearMap.comp_apply]
  rw [read3_sum_K]
  refine sum_congr rfl fun i _ => ?_
  rw [read3_legOp,read3_legOp]
  have := read3_smul sJ hsJ (fun k (_ : Unit) => ![a i,a i,e 2 l] k) ![a i ⬝ᵥ e 0 l,a i ⬝ᵥ e 1 l,1] K () ρ
  rw [Fin.prod_univ_three] at this
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,
    Matrix.tail_cons,mul_one] at this
  rw [← this]
  simp only [read3]
  refine sum_congr rfl fun y _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  fin_cases k <;> simp [setCol,qm_mulVec]

/-- **Two new legs: `⟨h,𝖣E_Jz⟩` is a three-leg reading of `h`.** -/
theorem pair_new_read {I : Type*} [Fintype I] (a : I → J → ℝ) (d : J) (e : Fin 3 → Λ → J → ℝ)
    (z : Λ → Ten J j) (h : Ten J j) :
    ⟪h, pairD a (sJ 0) (sJ 1) (insJ sJ d e z)⟫_ℝ=
      ∑ l,∑ i,((a i ⬝ᵥ e 0 l)*(a i ⬝ᵥ e 1 l))*∑ ρ : Rest sJ → J,
        (z l).ofLp ((splitE sJ hsJ).symm (fun _ => d,ρ))*
          read3 sJ hsJ (fun k (_ : Unit) => ![a i,a i,e 2 l] k) h ((),ρ) := by
  have n01 : sJ 0 ≠ sJ 1 := hsJ.ne (by decide)
  rw [← pairD_symm a n01,real_inner_comm,inner_insJ_read sJ hsJ]
  refine sum_congr rfl fun l _ => ?_
  simp only [read3_pairD sJ hsJ,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun ρ _ => by ring

omit [DecidableEq J] in
/-- The third column is linear. -/
theorem read3_col2_sum {κ : Type*} [Fintype κ] (u v : J → ℝ) (g : κ → ℝ) (w : κ → J → ℝ) (K : Ten J j)
    (ρ : Rest sJ → J) :
    read3 sJ hsJ (fun k (_ : Unit) => ![u,v,∑ q,g q • w q] k) K ((),ρ)=
      ∑ q,g q*read3 sJ hsJ (fun k (_ : Unit) => ![u,v,w q] k) K ((),ρ) := by
  simp only [read3,Fin.prod_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun q _ => by ring

end SlabHeat3D.Tensor
