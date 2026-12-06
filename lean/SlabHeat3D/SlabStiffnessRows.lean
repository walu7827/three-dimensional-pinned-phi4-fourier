import SlabHeat3D.SlabDistance

namespace SlabHeat3D
open Finset Matrix Filter
open scoped Matrix Real Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Matrix
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "Conf" => Field n M
variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (he : 0≤ε)
variable {v : Field n M} (hv : ∀ i,0≤v i)
local notation "H" => hartreeMatrix ν g ε v

theorem stiffness_row_mass (ν g ε : ℝ) (v : Conf) (i : I) :
    (∑ j,hartreeMatrix ν g ε v i j)=ν^2+3*ε*v i := by
  have e := hartree_bilinear ν g ε v (Pi.single i 1) (fun _ => 1)
  have t : slabIncidence *ᵥ (fun _ : I => (1:ℝ))=0 := by
    funext b
    rw [slab_incidence_apply]
    simp
  rw [t,dotProduct_zero,single_dotProduct] at e
  simpa [mulVec,dotProduct,Pi.single_apply,mul_ite] using e

include hg in
theorem stiffness_off_diagonal (i j : I) (h : i≠j) : H i j≤0 := by
  have e := open_hartree_minimum ν g ε hg v (Pi.single j 1) i (by
    intro l
    simp [Pi.single_apply,h]
    split <;> norm_num)
  simpa [mulVec_single_one,Matrix.col,Pi.single_apply,h] using e

theorem stiffness_bond_support (i j : I) (h : 1<slabSteps i j) : H i j=0 := by
  have ne : i≠j := by
    rintro rfl
    simp [slab_steps_self] at h
  have t (b : SlabBond n M) : slabIncidence b i*slabIncidence b j=0 := by
    have a := slab_bond_step b
    have z := slab_steps_symm (slabBondEnds b).1 (slabBondEnds b).2
    simp only [slabIncidence,Pi.sub_apply,Pi.single_apply]
    split_ifs <;> grind
  rw [hartreeMatrix,Matrix.add_apply,Matrix.diagonal_apply_ne _ ne,Matrix.smul_apply,
    Matrix.mul_apply]
  simp [t]

include hg in
/-- Restore the closing spring only to bound the diagonal. Its quadratic
form is nonnegative. Periodic loops can only reduce the diagonal. -/
theorem stiffness_diagonal_le (i : I) : H i i≤ν^2+3*ε*v i+6*g := by
  let x : Conf := Pi.single i 1
  have a := torus_bilinear ν g ε v x x
  simp only [x,single_dotProduct,one_mul,mulVec_single_one,Matrix.col,Matrix.transpose_apply] at a
  have b := torus_hartree_stencil ν g ε v x i
  rw [show x=Pi.single i (1:ℝ) from rfl,mulVec_single_one] at b
  have t : H i i≤torusHartree ν g ε v i i := by
    rw [a]
    apply le_add_of_nonneg_right
    exact mul_nonneg hg (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
  apply t.trans
  change torusHartree ν g ε v i i=_ at b
  rw [b,Pi.single_eq_same,mul_one]
  have u (z : I) : cycleDifference z x i≤2 := by
    simp only [cycleDifference,x,Pi.single_apply]
    split_ifs <;> norm_num
  have l := add_le_add (add_le_add (u (normalUnit n M)) (u (yUnit n M))) (u (zUnit n M))
  unfold x at l
  linarith only [mul_le_mul_of_nonneg_left l hg]


end
end SlabHeat3D
