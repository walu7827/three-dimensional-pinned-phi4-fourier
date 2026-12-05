import SlabHeat3D.LagPositive
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

open Matrix
variable {α β : Type*} [Fintype α] [Fintype β]

theorem row_gram_form (v : α → β → ℝ) (x : α → ℝ) :
    x ⬝ᵥ (of (fun i j => v i ⬝ᵥ v j)) *ᵥ x =
    ∑ z,(∑ i,x i*v i z)^2 := by
  simp only [dotProduct,mulVec,of_apply,mul_sum,sum_mul,sq]
  rw [sum_comm (s := (univ : Finset β))]
  apply sum_congr rfl; intro i _
  rw [sum_comm (s := (univ : Finset β))]
  exact sum_congr rfl fun j _ => sum_congr rfl fun z _ => by ring

theorem row_gram_psd (v : α → β → ℝ) :
    (of (fun i j => v i ⬝ᵥ v j)).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_,fun x => ?_⟩
  · ext; simp [dotProduct_comm]
  · rw [star_trivial,row_gram_form]
    exact sum_nonneg fun _ _ => sq_nonneg _

theorem entry_product_psd {A B : Matrix α α ℝ} (a : A.PosSemidef) (b : B.PosSemidef) :
    (of (fun i j => A i j * B i j)).PosSemidef :=
  (a.kronecker b).submatrix (fun i => (i,i))

/-- Tensor three copies before projecting. Powers are entrywise. -/
theorem triple_projection_psd {A B : Matrix α α ℝ} (a : A.PosSemidef) (b : B.PosSemidef)
    (ab : (A-B).PosSemidef) : (of (fun i j => A i j ^ 3 - B i j ^ 3)).PosSemidef := by
  have h := entry_product_psd ab (((entry_product_psd a a).add (entry_product_psd a b)).add
    (entry_product_psd b b))
  convert h using 1
  ext; simp only [of_apply,sub_apply,add_apply]; ring
end
end SlabHeat3D
