import SlabHeat3D.TorusHartreeProfile
namespace SlabHeat3D
open Matrix
open scoped Matrix BigOperators
noncomputable section
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M

private theorem boundary_sum_le {x : Field n M} (hx : ∀ j,0≤x j) (α : ℝ) :
    (∑ a : Face M,(x (left a)+x (right a)))≤2*∑ j,x j*endWeight α j := by
  have b (l : Fin (n+1)) : (∑ a : Face M,x (l,a)*endWeight α (l,a))≤∑ j,x j*endWeight α j := by
    conv_rhs => rw [Fintype.sum_prod_type]
    exact Finset.single_le_sum (fun (r : Fin (n+1)) (_ : r∈Finset.univ) => Finset.sum_nonneg (s:=Finset.univ) (fun (a : Face M) _ => mul_nonneg (hx (r,a)) (end_weight_pos α (r,a)).le)) (Finset.mem_univ l)
  have h := b 0
  change (∑ a : Face M,x (left a)*endWeight α (left (n:=n) a))≤_ at h
  have k := b (Fin.last n)
  change (∑ a : Face M,x (right a)*endWeight α (right (n:=n) a))≤_ at k
  simp only [end_weight_left,mul_one] at h
  simp only [end_weight_right,mul_one] at k
  rw [Finset.sum_add_distrib]; linarith only [h,k]

theorem open_torus_weighted_diagonal {ν g ε α B : ℝ} (hν : 0<ν) (hg : 0≤g)
    (hε : 0≤ε) (ha : 0≤α) (hd : 0<barrierMass ν g α) (hb : 0≤B)
    {v w : Field n M} (hv : ∀ i,0≤v i) (hw : ∀ i,0≤w i)
    (gap : ∀ j,|w j-v j|≤B*endWeight α j) (i : I) :
    |(hartreeMatrix ν g ε v)⁻¹ i i-(torusHartree ν g ε w)⁻¹ i i|≤
      ((3*ε*B+2*g)/(ν^2*barrierMass ν g α))*endWeight α i := by
  let K := hartreeMatrix ν g ε v
  let P := torusHartree ν g ε w
  let x := K⁻¹.col i
  let y := P⁻¹.col i
  let u := endWeight (n:=n) (M:=M) α
  let S := ∑ j,x j*u j
  let H := 1/ν^2
  have hh : 0≤H := by dsimp [H]; positivity
  have xp (j : I) : 0≤x j := physical_green_nonnegative hν hg hε hv j i
  have yp (j : I) : 0≤y j := torus_green_nonnegative hν hg hε hw j i
  have ym (j : I) : y j≤H := torus_green_entry_le hν hg hε hw j i
  have sym (j : I) : x j=K⁻¹ i j := real_green_symmetric (physical_hartree_posDef hν hg hε hv) i j
  have sb : S≤u i/barrierMass ν g α := by dsimp only [S]; simp_rw [sym]; exact physical_green_weighted hν hg hε ha hd hv i
  have b1 : |∑ j,(w j-v j)*x j*y j|≤(B*H)*S := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    dsimp only [S]; rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro j _
    rw [abs_mul,abs_mul,abs_of_nonneg (xp j),abs_of_nonneg (yp j)]
    calc
      _ ≤ ((B*u j)*x j)*H := mul_le_mul (mul_le_mul_of_nonneg_right (gap j) (xp j)) (ym j) (yp j)
        (mul_nonneg (mul_nonneg hb (end_weight_pos _ _).le) (xp j))
      _ = _ := by ring
  have b2 : |∑ a : Face M,(x (left a)-x (right a))*(y (left a)-y (right a))|≤H*(2*S) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (boundary_sum_le xp α) hh)
    rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro a _
    have by' : |y (left a)-y (right a)|≤H := abs_le.mpr ⟨by linarith only [ym (right a),yp (left a)],by linarith only [ym (left a),yp (right a)]⟩
    have bx : |x (left a)-x (right a)|≤x (left a)+x (right a) := abs_le.mpr ⟨by linarith only [xp (left a)],by linarith only [xp (right a)]⟩
    rw [abs_mul,mul_comm H]
    exact mul_le_mul bx by' (abs_nonneg _) (add_nonneg (xp _) (xp _))
  have eq := open_torus_diagonal_difference hν hg hε hv hw i
  change |x i-y i|≤_
  rw [eq]
  apply (abs_add_le _ _).trans
  rw [abs_mul (3*ε),abs_mul g,abs_of_nonneg (show 0≤3*ε by positivity),abs_of_nonneg hg]
  apply (add_le_add (mul_le_mul_of_nonneg_left b1 (by positivity)) (mul_le_mul_of_nonneg_left b2 hg)).trans
  calc
    _ = ((3*ε*B+2*g)*H)*S := by ring
    _ ≤ ((3*ε*B+2*g)*H)*(u i/barrierMass ν g α) := mul_le_mul_of_nonneg_left sb (by positivity)
    _ = _ := by dsimp only [H,u]; ring

end
end SlabHeat3D
