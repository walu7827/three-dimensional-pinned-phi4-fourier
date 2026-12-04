import SlabHeat3D.ArraySandwich
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false


variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i,Fintype (X i)]

private theorem degree_sum_sq (f : ι → ℝ) :
    (∑ i,f i)^2≤(Fintype.card ι:ℝ)*∑ i,f i^2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1:ℝ)) f

/-- R21 §2 step 3. A uniform bound on the rectangular blocks gives
an operator bound on their direct sum at the cost of the number of
degrees. No factor depends on the dimensions of the tensor spaces. -/
theorem degree_direct_sum (A : Sigma X → Sigma X → ℝ) {R : ℝ}
    (h : ∀ i j,ArrayOperatorBound (fun a b => A ⟨i,a⟩ ⟨j,b⟩) R) :
    ArrayOperatorBound A ((Fintype.card ι:ℝ)*R) := by
  intro x
  let N := (Fintype.card ι:ℝ)
  let y := fun i (a : X i) j => ∑ b,A ⟨i,a⟩ ⟨j,b⟩*x ⟨j,b⟩
  let T := ∑ z,x z^2
  have row (i : ι) : (∑ a,(∑ j,y i a j)^2)≤N*(R^2*T) := by
    refine (Finset.sum_le_sum (fun a _ => degree_sum_sq (y i a))).trans ?_
    rw [←Finset.mul_sum,Finset.sum_comm]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    unfold T
    rw [Fintype.sum_sigma,Finset.mul_sum]
    exact Finset.sum_le_sum (fun j _ => h i j (fun b => x ⟨j,b⟩))
  rw [Fintype.sum_sigma]
  simp_rw [Fintype.sum_sigma (f:=fun z => A _ z*x z)]
  exact (Finset.sum_le_sum (fun i _ => row i)).trans_eq (by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    unfold N T
    ring)

end
end SlabHeat3D
