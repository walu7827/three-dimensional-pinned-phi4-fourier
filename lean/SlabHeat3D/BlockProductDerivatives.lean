import SlabHeat3D.InterpolationDerivatives
namespace SlabHeat3D
open Finset MeasureTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false

local notation "W" => Set.Icc (0:ℝ) 1

variable {ι : Type*} [DecidableEq ι]

def addInsertion (k : ι → ℕ) (i j : ι) := k j+if j=i then 1 else 0

theorem insertion_sum (s : Finset ι) (k : ι → ℕ) {i : ι} (hi : i ∈ s) :
    (∑ j ∈ s,addInsertion k i j)=(∑ j ∈ s,k j)+1 := by
  simp [addInsertion,Finset.sum_add_distrib,hi]

def variedProduct (s : Finset ι) (f : ι → ℝ → ℝ) (k : ι → ℕ) (t : ℝ) :=
  ∏ i ∈ s,iteratedDerivWithin (k i) (f i) W t

def firstProduct (s : Finset ι) (f : ι → ℝ → ℝ) (t : ℝ) :=
  ∑ i ∈ s,variedProduct s f (addInsertion 0 i) t

def secondProduct (s : Finset ι) (f : ι → ℝ → ℝ) (t : ℝ) :=
  ∑ i ∈ s,∑ j ∈ s,variedProduct s f (addInsertion (addInsertion 0 i) j) t

variable (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s,TwiceAlong (f i) (derivWithin (f i) W) (iteratedDerivWithin 2 (f i) W))
include hf

theorem varied_product_deriv (k : ι → ℕ) (hk : ∀ i ∈ s,k i≤1) {t : ℝ} (ht : t ∈ W) :
    HasDerivWithinAt (variedProduct s f k) (∑ i ∈ s,variedProduct s f (addInsertion k i) t) W t := by
  have a (i : ι) (hi : i ∈ s) :
      HasDerivWithinAt (iteratedDerivWithin (k i) (f i) W)
        (iteratedDerivWithin (k i+1) (f i) W t) W t := by
    rcases Nat.eq_zero_or_pos (k i) with z|z
    · simpa only [z,Nat.zero_add,iteratedDerivWithin_zero,iteratedDerivWithin_one] using (hf i hi t ht).1
    have e : k i=1 := by have := hk i hi; omega
    rw [e,iteratedDerivWithin_one]
    exact (hf i hi t ht).2
  apply (HasDerivWithinAt.fun_finset_prod a).congr_deriv
  apply Finset.sum_congr rfl
  intro i hi
  rw [variedProduct,←Finset.prod_erase_mul _ _ hi,smul_eq_mul]
  congr 1
  · exact Finset.prod_congr rfl (fun j hj => by simp [addInsertion,(Finset.mem_erase.mp hj).1])
  · simp [addInsertion]

/-- Differentiate the product twice, with an ordered pair of marked
blocks. Equal marks give the second derivative of one cumulant. -/
theorem twice_along_product :
    TwiceAlong (fun t => ∏ i ∈ s,f i t) (firstProduct s f) (secondProduct s f) := by
  intro t ht
  constructor
  · simpa only [variedProduct,Pi.zero_apply,iteratedDerivWithin_zero,firstProduct] using
      varied_product_deriv s f hf 0 (by simp) ht
  · apply HasDerivWithinAt.fun_sum
    intro i _
    exact varied_product_deriv s f hf (addInsertion 0 i) (fun j _ => by
      unfold addInsertion; simp only [Pi.zero_apply]; split <;> decide) ht

end
end SlabHeat3D
