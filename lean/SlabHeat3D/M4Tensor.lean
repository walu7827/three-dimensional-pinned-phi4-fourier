import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# M4: one-leg operators on tensors of degree `j`

Paper, growing.tex, notation: "a subscript `[j]` for the sum of a one-leg
operator over the `j` legs", `𝖢_j=∑_{i≤j}(C^T)_i`. A degree-`j` tensor is a
function of `j` slot labels in `J`; we use the plain Euclidean inner
product `∑_a K(a)L(a)` (the factorial normalization of the paper is a scalar
and does not change operator bounds).

`legOp A r` lets the matrix `A` act on leg `r`:
`(A_rK)(a)=∑_s A_{a_r,s}K(a[r↦s])`. Its adjoint is `(Aᵀ)_r`, and operators on
different legs commute.
-/

namespace SlabHeat3D.Tensor
open Function Finset

variable {J : Type*} [Fintype J] [DecidableEq J] {j : ℕ}

/-- Tensors of degree `j` over the slot labels `J`. -/
abbrev Ten (J : Type*) [Fintype J] (j : ℕ) := EuclideanSpace ℝ (Fin j → J)

/-- `A` acting on leg `r`. -/
noncomputable def legOp (A : Matrix J J ℝ) (r : Fin j) : Ten J j →L[ℝ] Ten J j :=
  LinearMap.toContinuousLinearMap
    { toFun := fun K => WithLp.toLp 2 fun a => ∑ s,A (a r) s*K.ofLp (update a r s)
      map_add' := fun K L => by
        ext a; simp [mul_add,sum_add_distrib]
      map_smul' := fun c K => by
        ext a; simp [mul_sum]; exact sum_congr rfl fun s _ => by ring }

@[simp] theorem legOp_apply (A : Matrix J J ℝ) (r : Fin j) (K : Ten J j) (a : Fin j → J) :
    (legOp A r K).ofLp a=∑ s,A (a r) s*K.ofLp (update a r s) := rfl

/-- Splitting off leg `r`. -/
theorem split_symm_apply (r : Fin j) (c : J) (ρ : {i // i ≠ r} → J) :
    (Equiv.piSplitAt r (fun _ => J)).symm (c,ρ) r=c := by
  simp [Equiv.piSplitAt]

theorem split_symm_update (r : Fin j) (c s : J) (ρ : {i // i ≠ r} → J) :
    update ((Equiv.piSplitAt r (fun _ => J)).symm (c,ρ)) r s=(Equiv.piSplitAt r (fun _ => J)).symm (s,ρ) := by
  ext i
  by_cases h : i=r
  · subst h; simp [Equiv.piSplitAt]
  · simp [Equiv.piSplitAt,update_of_ne h,h]

/-- Sums over tensor labels, with leg `r` split off. -/
theorem sum_split (r : Fin j) (f : (Fin j → J) → ℝ) :
    ∑ a,f a=∑ ρ : {i // i ≠ r} → J,∑ c,f ((Equiv.piSplitAt r (fun _ => J)).symm (c,ρ)) := by
  rw [← (Equiv.piSplitAt r (fun _ => J)).symm.sum_comp,Fintype.sum_prod_type,sum_comm]

theorem rinner (x y : ℝ) : inner ℝ x y=x*y := by
  rw [real_inner_eq_re_inner]; simp [mul_comm]

/-- **The adjoint of a one-leg operator** is the one-leg operator of the transpose. -/
theorem inner_legOp (A : Matrix J J ℝ) (r : Fin j) (K L : Ten J j) :
    inner ℝ (legOp A r K) L=inner ℝ K (legOp A.transpose r L) := by
  simp only [PiLp.inner_apply,legOp_apply,rinner,Matrix.transpose_apply]
  rw [sum_split r,sum_split r]
  refine sum_congr rfl fun ρ _ => ?_
  simp only [split_symm_apply,split_symm_update,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun c _ => sum_congr rfl fun s _ => by ring

theorem legOp_adjoint (A : Matrix J J ℝ) (r : Fin j) :
    ContinuousLinearMap.adjoint (legOp A r)=legOp A.transpose r := by
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro K L
  rw [inner_legOp,Matrix.transpose_transpose]

/-- **Operators on different legs commute.** -/
theorem legOp_comm (A B : Matrix J J ℝ) {r l : Fin j} (h : r ≠ l) :
    (legOp A r).comp (legOp B l)=(legOp B l).comp (legOp A r) := by
  ext K a
  simp only [ContinuousLinearMap.comp_apply,legOp_apply,update_of_ne h.symm,update_of_ne h,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => sum_congr rfl fun s _ => ?_
  rw [update_comm h]; ring

/-- `A_rB_r=(AB)_r`. -/
theorem legOp_mul (A B : Matrix J J ℝ) (r : Fin j) :
    (legOp A r).comp (legOp B r)=legOp (A*B) r := by
  ext K a
  simp only [ContinuousLinearMap.comp_apply,legOp_apply,update_idem,update_self,Matrix.mul_apply,
    mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun t _ => sum_congr rfl fun s _ => by ring

theorem legOp_add (A B : Matrix J J ℝ) (r : Fin j) : legOp (A+B) r=legOp A r+legOp B r := by
  ext K a; simp [add_mul,sum_add_distrib]

theorem legOp_smul (c : ℝ) (A : Matrix J J ℝ) (r : Fin j) : legOp (c • A) r=c • legOp A r := by
  ext K a; simp [mul_sum,mul_assoc]

theorem legOp_one (r : Fin j) : legOp (1 : Matrix J J ℝ) r=1 := by
  ext K a
  simp only [legOp_apply,Matrix.one_apply,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,if_true,
    update_eq_self,ContinuousLinearMap.one_apply]

theorem legOp_sum {ι : Type*} (S : Finset ι) (A : ι → Matrix J J ℝ) (r : Fin j) :
    legOp (∑ i ∈ S,A i) r=∑ i ∈ S,legOp (A i) r := by
  ext K a; simp [sum_mul,legOp_apply,Matrix.sum_apply]; exact sum_comm

/-- The fibre of `K` along leg `r` at the other labels `ρ`. -/
def fibre (r : Fin j) (K : Ten J j) (ρ : {i // i ≠ r} → J) (c : J) : ℝ :=
  K.ofLp ((Equiv.piSplitAt r (fun _ => J)).symm (c,ρ))

/-- **The quadratic form of a one-leg operator is the sum over fibres.** -/
theorem inner_legOp_fibre (A : Matrix J J ℝ) (r : Fin j) (K : Ten J j) :
    inner ℝ (legOp A r K) K=∑ ρ,∑ c,∑ s,fibre r K ρ c*A c s*fibre r K ρ s := by
  simp only [PiLp.inner_apply,legOp_apply,rinner]
  rw [sum_split r]
  refine sum_congr rfl fun ρ _ => sum_congr rfl fun c _ => ?_
  simp only [split_symm_apply,split_symm_update,fibre,sum_mul]
  exact sum_congr rfl fun s _ => by ring

theorem norm_sq_fibre (r : Fin j) (K : Ten J j) : ‖K‖^2=∑ ρ,∑ c,fibre r K ρ c^2 := by
  rw [EuclideanSpace.norm_sq_eq,sum_split r]
  simp [fibre,sq_abs]

/-- If `vᵀAv≤κ|v|²` for all `v`, then `⟨A_rK,K⟩≤κ‖K‖²`. -/
theorem inner_legOp_le (A : Matrix J J ℝ) (r : Fin j) {κ : ℝ}
    (hA : ∀ v : J → ℝ,∑ c,∑ s,v c*A c s*v s ≤ κ*∑ c,v c^2) (K : Ten J j) :
    inner ℝ (legOp A r K) K ≤ κ*‖K‖^2 := by
  rw [inner_legOp_fibre,norm_sq_fibre r,mul_sum]
  exact sum_le_sum fun ρ _ => hA _

/-- If `vᵀAv≥0` for all `v`, then `⟨A_rK,K⟩≥0`. -/
theorem inner_legOp_nonneg (A : Matrix J J ℝ) (r : Fin j)
    (hA : ∀ v : J → ℝ,0 ≤ ∑ c,∑ s,v c*A c s*v s) (K : Ten J j) : 0 ≤ inner ℝ (legOp A r K) K := by
  rw [inner_legOp_fibre]; exact sum_nonneg fun ρ _ => hA _

theorem fibre_legOp (A : Matrix J J ℝ) (r : Fin j) (K : Ten J j) (ρ : {i // i ≠ r} → J) (c : J) :
    fibre r (legOp A r K) ρ c=∑ s,A c s*fibre r K ρ s := by
  simp [fibre,split_symm_apply,split_symm_update]

/-- If `|Av|²≤c₀²|v|²` then `‖A_rK‖≤c₀‖K‖`. -/
theorem norm_legOp_le (A : Matrix J J ℝ) (r : Fin j) {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (hA : ∀ v : J → ℝ,∑ c,(∑ s,A c s*v s)^2 ≤ c₀^2*∑ c,v c^2) (K : Ten J j) :
    ‖legOp A r K‖ ≤ c₀*‖K‖ := by
  have h : ‖legOp A r K‖^2 ≤ (c₀*‖K‖)^2 := by
    rw [norm_sq_fibre r,mul_pow,norm_sq_fibre r,mul_sum]
    refine sum_le_sum fun ρ _ => ?_
    simp only [fibre_legOp]
    exact hA _
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num)).mp h

end SlabHeat3D.Tensor
