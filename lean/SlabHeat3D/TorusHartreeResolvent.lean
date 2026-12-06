import SlabHeat3D.HartreeDepthBarrier
namespace SlabHeat3D
open Matrix
open scoped Matrix BigOperators
noncomputable section
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M

theorem real_green_symmetric {K : Matrix I I ℝ} (hk : K.PosDef) (i j : I) : K⁻¹ j i=K⁻¹ i j := by
  have h : K⁻¹ᵀ=K⁻¹ := by simpa only [conjTranspose_eq_transpose_of_trivial] using hk.inv.isHermitian.eq
  exact congrArg (fun A : Matrix I I ℝ => A i j) h

theorem green_column_solve {K : Matrix I I ℝ} (hk : K.PosDef) (i : I) : K *ᵥ K⁻¹.col i=Pi.single i 1 := by
  rw [←mulVec_single_one,mulVec_mulVec,mul_nonsing_inv K (K.isUnit_iff_isUnit_det.mp hk.isUnit),one_mulVec]

theorem open_diagonal_change (ν g ε : ℝ) (v w x y : Field n M) :
    x ⬝ᵥ (hartreeMatrix ν g ε w *ᵥ y)-y ⬝ᵥ (hartreeMatrix ν g ε v *ᵥ x)=
      3*ε*∑ j,(w j-v j)*x j*y j := by
  rw [hartree_bilinear,hartree_bilinear,dotProduct_comm (slabIncidence *ᵥ y),
    add_sub_add_right_eq_sub,←Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _; ring

theorem open_torus_diagonal_difference {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
    {v w : Field n M} (hv : ∀ i,0≤v i) (hw : ∀ i,0≤w i) (i : I) :
    let K := hartreeMatrix ν g ε v
    let P := torusHartree ν g ε w
    let x := K⁻¹.col i
    let y := P⁻¹.col i
    x i-y i=(3*ε)*(∑ j,(w j-v j)*x j*y j)+
      g*(∑ a : Face M,(x (left a)-x (right a))*(y (left a)-y (right a))) := by
  intro K P x y
  have ex : K *ᵥ x=Pi.single i 1 := green_column_solve (physical_hartree_posDef hν hg hε hv) i
  have ey : P *ᵥ y=Pi.single i 1 := green_column_solve (torus_hartree_posDef hν hg hε hw) i
  have c := open_diagonal_change ν g ε v w x y
  have b := torus_bilinear ν g ε w x y
  change x ⬝ᵥ (P *ᵥ y)=_ at b
  rw [ey,dotProduct_single_one] at b
  change _-y ⬝ᵥ (K *ᵥ x)=_ at c
  rw [ex,dotProduct_single_one] at c; linarith only [b,c]

theorem torus_diagonal_difference {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
    {c d : ℝ} (c0 : 0≤c) (d0 : 0≤d) (i : I) :
    let K := torusHartree ν g ε (fun _ : I => c)
    let P := torusHartree ν g ε (fun _ : I => d)
    let x := K⁻¹.col i
    let y := P⁻¹.col i
    x i-y i=(3*ε)*(d-c)*(x ⬝ᵥ y) := by
  intro K P x y
  have ex : K *ᵥ x=Pi.single i 1 := green_column_solve (torus_hartree_posDef hν hg hε (fun _ => c0)) i
  have ey : P *ᵥ y=Pi.single i 1 := green_column_solve (torus_hartree_posDef hν hg hε (fun _ => d0)) i
  have a := torus_bilinear ν g ε (fun _ => d) x y
  have b := torus_bilinear ν g ε (fun _ => c) y x
  change x ⬝ᵥ (P *ᵥ y)=_ at a
  change y ⬝ᵥ (K *ᵥ x)=_ at b
  rw [ey,dotProduct_single_one] at a; rw [ex,dotProduct_single_one] at b
  have e := open_diagonal_change ν g ε (fun _ => c) (fun _ => d) x y
  simp only [mul_assoc,←Finset.mul_sum] at e
  have swap (a : Face M) : (y (left a)-y (right a))*(x (left a)-x (right a))=
      (x (left a)-x (right a))*(y (left a)-y (right a)) := mul_comm _ _
  simp_rw [swap] at b
  unfold dotProduct; linarith only [a,b,e]

theorem torus_diagonal_lipschitz {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
    {c d : ℝ} (c0 : 0≤c) (d0 : 0≤d) (i : I) :
    |(torusHartree ν g ε (fun _ : I => c))⁻¹ i i-(torusHartree ν g ε (fun _ : I => d))⁻¹ i i|≤
      (3*ε/ν^4)*|c-d| := by
  let K := torusHartree ν g ε (fun _ : I => c)
  let P := torusHartree ν g ε (fun _ : I => d)
  let x := K⁻¹.col i
  let y := P⁻¹.col i
  have pos (j : I) : 0≤x j := torus_green_nonnegative hν hg hε (fun _ => c0) j i
  have posY (j : I) : 0≤y j := torus_green_nonnegative hν hg hε (fun _ => d0) j i
  have sym (j : I) : x j=K⁻¹ i j := real_green_symmetric (torus_hartree_posDef hν hg hε (fun _ => c0)) i j
  have sum : (∑ j,x j)≤1/ν^2 := by simp_rw [sym]; exact torus_green_row_sum hν hg hε (fun _ => c0) i
  have bound : x ⬝ᵥ y≤(1/ν^2)*(1/ν^2) := by
    unfold dotProduct; apply (Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (torus_green_entry_le hν hg hε (fun _ => d0) j i) (pos j))).trans
    rw [←Finset.sum_mul]; exact mul_le_mul_of_nonneg_right sum (by positivity)
  have e := torus_diagonal_difference hν hg hε c0 d0 i
  change x i-y i=(3*ε)*(d-c)*(x ⬝ᵥ y) at e
  change |x i-y i|≤_
  have xy : 0≤x ⬝ᵥ y := Finset.sum_nonneg (fun j _ => mul_nonneg (pos j) (posY j))
  rw [e,abs_mul,abs_mul,abs_of_nonneg (by positivity : 0≤3*ε),abs_sub_comm d c,
    abs_of_nonneg xy]
  apply (mul_le_mul_of_nonneg_left bound (mul_nonneg (by positivity) (abs_nonneg _))).trans_eq
  ring

end
end SlabHeat3D
