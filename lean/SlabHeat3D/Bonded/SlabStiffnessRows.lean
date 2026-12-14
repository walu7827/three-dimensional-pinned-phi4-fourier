import SlabHeat3D.SlabStiffnessRows
import SlabHeat3D.Bonded.Base
import SlabHeat3D.Bonded.HartreeSlab
import SlabHeat3D.Bonded.Slab
import SlabHeat3D.Bonded.SlabDistance
import SlabHeat3D.Bonded.SlabGreenComparison
namespace SlabHeat3D.Bonded
open Finset Matrix Filter
open scoped Matrix Real Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Matrix
variable {n M : ℕ} [NeZero M]
variable [BondWeights n]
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
    simp only [slabIncidence,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.single_apply]
    split_ifs <;> grind
  rw [hartreeMatrix,Matrix.add_apply,Matrix.diagonal_apply_ne _ ne,Matrix.smul_apply,
    Matrix.mul_apply]
  simp [t]

theorem bondScale_sq_le (e : SlabBond n M) : bondScale e*bondScale e≤1 := by
  rcases e with ⟨j,a⟩|e
  · simp only [bondScale]; rw [Real.mul_self_sqrt (bondW_nonneg j)]; exact bondW_le_one j
  · simp [bondScale]

include hg in
/-- Weakening bonds lowers the quadratic form; compare with the
full-strength slab, whose diagonal is at most `ν²+3εv+6g`. -/
theorem stiffness_diagonal_le (i : I) : H i i≤ν^2+3*ε*v i+6*g := by
  let x : Conf := Pi.single i 1
  have hx (A : Matrix I I ℝ) : x ⬝ᵥ (A *ᵥ x)=A i i := by
    simp [x,mulVec_single_one,single_dotProduct]
  have c : H i i≤SlabHeat3D.hartreeMatrix ν g ε v i i := by
    rw [←hx H,←hx (SlabHeat3D.hartreeMatrix ν g ε v),hartree_bilinear,SlabHeat3D.hartree_bilinear]
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ hg
    simp only [dotProduct,slab_incidence_apply,SlabHeat3D.slab_incidence_apply]
    apply Finset.sum_le_sum; intro e _
    have := bondScale_sq_le e
    have d := mul_self_nonneg (x (slabBondEnds e).2-x (slabBondEnds e).1)
    nlinarith only [this,d]
  exact c.trans (SlabHeat3D.stiffness_diagonal_le hg i)

end
end SlabHeat3D.Bonded
