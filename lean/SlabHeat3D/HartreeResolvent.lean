import SlabHeat3D.HartreeSlab

namespace SlabHeat3D
open Matrix
open scoped BigOperators Matrix
noncomputable section
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ}

def hartreeColumn (ν g ε : ℝ) (v : Field n M) (i : Site n M) : Field n M :=
  (hartreeMatrix ν g ε v)⁻¹.col i

def hartreeDiagonal (ν g ε : ℝ) (v : Field n M) (i : Site n M) :=
  hartreeColumn ν g ε v i i

variable (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
include hν hg hε

theorem physical_hartree_column_solve {v : Field n M} (hv : ∀ i,0≤v i) (i : Site n M) :
    hartreeMatrix ν g ε v *ᵥ hartreeColumn ν g ε v i=Pi.single i 1 := by
  let A := hartreeMatrix ν g ε v
  have hu := (physical_hartree_posDef hν hg hε hv).isUnit
  change A *ᵥ A⁻¹.col i=_
  rw [←mulVec_single_one,mulVec_mulVec,Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hu),one_mulVec]

/-- A diagonal entry and the squared Euclidean norm of its entire
inverse column are bounded uniformly in the two slab dimensions. -/
theorem physical_hartree_column_bounds {v : Field n M} (hv : ∀ i,0≤v i) (i : Site n M) :
    0<hartreeDiagonal ν g ε v i ∧ hartreeDiagonal ν g ε v i≤1/ν^2 ∧
    (∑ j,(hartreeColumn ν g ε v i j)^2)≤1/ν^4 := by
  let X := hartreeColumn ν g ε v i
  have hc := physical_hartree_coercive (ν:=ν) hg hε hv X
  rw [show hartreeMatrix ν g ε v *ᵥ X=Pi.single i 1 from physical_hartree_column_solve hν hg hε hv i,dotProduct_single_one] at hc
  have hs : X i^2≤∑ j,X j^2 := Finset.single_le_sum (fun j _ => sq_nonneg (X j)) (Finset.mem_univ i)
  have h0 : 0<X i := (physical_hartree_posDef hν hg hε hv).inv.diag_pos
  have hd : X i≤1/ν^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hν)).mpr
    by_contra! h
    nlinarith only [mul_pos (sub_pos.mpr h) h0,mul_le_mul_of_nonneg_left hs (sq_nonneg ν),hc]
  refine ⟨h0,hd,?_⟩
  apply (le_div_iff₀ (by positivity : 0<ν^4)).mpr
  nlinarith only [mul_le_mul_of_nonneg_left hc (sq_nonneg ν),(le_div_iff₀ (sq_pos_of_pos hν)).mp hd]

/-- The diagonal resolvent difference, with both complete inverse
columns evaluated in the actual free/periodic matrix. -/
theorem physical_hartree_diagonal_difference {v w : Field n M} (hv : ∀ i,0≤v i) (hw : ∀ i,0≤w i) (i : Site n M) :
    hartreeDiagonal ν g ε v i-hartreeDiagonal ν g ε w i=
      (3*ε)*∑ j,(w j-v j)*hartreeColumn ν g ε v i j*hartreeColumn ν g ε w i j := by
  let X := hartreeColumn ν g ε v i
  let Y := hartreeColumn ν g ε w i
  have h1 := hartree_bilinear ν g ε w X Y
  have h2 := hartree_bilinear ν g ε v Y X
  rw [show hartreeMatrix ν g ε w *ᵥ Y=Pi.single i 1 from physical_hartree_column_solve hν hg hε hw i,dotProduct_single_one] at h1
  rw [show hartreeMatrix ν g ε v *ᵥ X=Pi.single i 1 from physical_hartree_column_solve hν hg hε hv i,dotProduct_single_one,
    dotProduct_comm (slabIncidence *ᵥ Y) (slabIncidence *ᵥ X)] at h2
  change X i-Y i=3*ε*∑ j,(w j-v j)*X j*Y j
  rw [h1,h2,add_sub_add_right_eq_sub,←Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _; ring

theorem physical_hartree_diagonal_lipschitz {v w : Field n M} (hv : ∀ i,0≤v i) (hw : ∀ i,0≤w i)
    (i : Site n M) {D : ℝ} (hD : 0≤D) (hvw : ∀ j,|w j-v j|≤D) :
    |hartreeDiagonal ν g ε v i-hartreeDiagonal ν g ε w i|≤(3*ε/ν^4)*D := by
  let X := hartreeColumn ν g ε v i
  let Y := hartreeColumn ν g ε w i
  have hx := (physical_hartree_column_bounds hν hg hε hv i).2.2
  have hy := (physical_hartree_column_bounds hν hg hε hw i).2.2
  change (∑ j,X j^2)≤1/ν^4 at hx
  change (∑ j,Y j^2)≤1/ν^4 at hy
  have hb : ∀ j, |(w j-v j)*X j*Y j|≤D*((X j^2+Y j^2)/2) := by
    intro j
    simp only [abs_mul,mul_assoc]
    apply mul_le_mul (hvw j) _ (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hD
    nlinarith only [sq_nonneg (|X j|-|Y j|),sq_abs (X j),sq_abs (Y j)]
  have hu : |∑ j,(w j-v j)*X j*Y j|≤D*(1/ν^4) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun j _ => hb j)).trans ?_)
    rw [←Finset.mul_sum,←Finset.sum_div,Finset.sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (by linarith) hD
  rw [physical_hartree_diagonal_difference hν hg hε hv hw,abs_mul,abs_of_nonneg (by positivity : 0≤3*ε)]
  exact (mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq (by ring)

end
end SlabHeat3D
