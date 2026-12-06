import SlabHeat3D.ReplicaRow
namespace SlabHeat3D
open MeasureTheory
open scoped BigOperators
noncomputable section
variable {n M : ℕ} [NeZero M]

private theorem positive_row_estimate {I : Type*} [Fintype I] (c : I → ℝ) (A : I → I → ℝ) (K : ℝ)
    (hA : ∀ i j,0≤A i j) (hs : ∀ i j,A i j=A j i) (hr : ∀ i,∑ j,A i j≤K) :
    (∑ i,∑ j,c i*c j*A i j) ≤ K*∑ i,c i^2 := by
  let L := ∑ i,∑ j,(c i)^2*A i j
  have he : (∑ i,∑ j,(c j)^2*A i j)=L := by
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _; rw [hs j i]
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => Finset.sum_le_sum (s:=Finset.univ) (fun j _ =>
    mul_le_mul_of_nonneg_right (show 2*(c i*c j)≤c i^2+c j^2 by nlinarith only [sq_nonneg (c i-c j)]) (hA i j)))
  simp only [add_mul,Finset.sum_add_distrib,mul_assoc,←Finset.mul_sum] at h
  have hL : L≤K*∑ i,c i^2 := by
    rw [Finset.mul_sum]; dsimp only [L]
    apply Finset.sum_le_sum; intro i _; rw [←Finset.mul_sum,mul_comm K]
    exact mul_le_mul_of_nonneg_left (hr i) (sq_nonneg _)
  have h2 : 2*(∑ i,∑ j,c i*(c j*A i j))≤L+L := by
    rw [he] at h
    simpa only [L,←Finset.mul_sum] using h
  simp_rw [mul_assoc]; linarith only [h2,hL]

/-- Quadratic estimate for linear and cubic differences at a fixed
midpoint of two original slab samples. The bound uses the physical
susceptibility row sum and the exact unnormalized partition. -/
theorem original_replica_quadratic_bound {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g)
    (hε : 0≤ε) (hε1 : ε≤1) (s u v : Field n M) :
    (∫ r : Field n M, (∑ i,(u i*ν^2*r i+v i*ε*r i^3))^2*replicaWeight ν g ε s r)≤
      (((ν^2+3/(2*ν^2))/2)*replicaPartition ν g ε s)*(∑ i,(|u i|+|v i|)^2) := by
  let c := fun i => |u i|+|v i|
  let m := replicaMoment ν g ε s
  let W := replicaWeight ν g ε s
  let B := fun i (r : Field n M) => u i*ν^2*r i+v i*ε*r i^3
  let A := replicaKernel ν g ε s
  let term := fun i j (k l : ℕ) (r : Field n M) => (r i^k*r j^l)*W r
  have it (i j k l) : Integrable (term i j k l) := replica_two_powers_integrable hν hg hε s i j k l
  let ab := fun (i j : Site n M) => (u i*ν^2)*(u j*ν^2)
  let ad := fun (i j : Site n M) => (u i*ν^2)*(v j*ε)
  let cb := fun (i j : Site n M) => (v i*ε)*(u j*ν^2)
  let cd := fun (i j : Site n M) => (v i*ε)*(v j*ε)
  let F := fun i j (r : Field n M) => B i r*B j r*W r
  have hf (i j) : F i j=fun r => ((ab i j*term i j 1 1 r+ad i j*term i j 1 3 r)+
      cb i j*term i j 3 1 r)+cd i j*term i j 3 3 r := by funext r; dsimp [F,B,ab,ad,cb,cd,term]; ring
  have hi (i j) : Integrable (F i j) := by
    rw [hf]; exact ((((it i j 1 1).const_mul _).add ((it i j 1 3).const_mul _)).add ((it i j 3 1).const_mul _)).add ((it i j 3 3).const_mul _)
  have hle (i j) : (∫ r,F i j r)≤c i*c j*A i j := by
    rw [hf,integral_add,integral_add,integral_add] <;>
      first | exact (it _ _ _ _).const_mul _ | exact ((it _ _ _ _).const_mul _).add ((it _ _ _ _).const_mul _) |
        exact (((it _ _ _ _).const_mul _).add ((it _ _ _ _).const_mul _)).add ((it _ _ _ _).const_mul _) | skip
    simp only [integral_const_mul]
    change ab i j*m i j 1 1+ad i j*m i j 1 3+cb i j*m i j 3 1+cd i j*m i j 3 3≤_
    have hu (i) : |u i|≤c i := le_add_of_nonneg_right (abs_nonneg _)
    have hv (i) : |v i|≤c i := le_add_of_nonneg_left (abs_nonneg _)
    have hm (k l : ℕ) : 0≤m i j (2*k+1) (2*l+1) := original_replica_odd_pair hν hg hε s i j k l
    have hcoef {x y : ℝ} (hx : |x|≤c i) (hy : |y|≤c j) : x*y≤c i*c j := by
      apply (le_abs_self _).trans; rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
    have h11 := mul_le_mul_of_nonneg_right (hcoef (hu i) (hu j)) (mul_nonneg (mul_nonneg (sq_nonneg ν) (sq_nonneg ν)) (hm 0 0))
    have h13 := mul_le_mul_of_nonneg_right (hcoef (hu i) (hv j)) (mul_nonneg (mul_nonneg (sq_nonneg ν) hε) (hm 0 1))
    have h31 := mul_le_mul_of_nonneg_right (hcoef (hv i) (hu j)) (mul_nonneg (mul_nonneg hε (sq_nonneg ν)) (hm 1 0))
    have h33 := mul_le_mul_of_nonneg_right (hcoef (hv i) (hv j)) (mul_nonneg (mul_nonneg hε hε) (hm 1 1))
    dsimp only [A,replicaKernel,ab,ad,cb,cd,m] at *
    norm_num only [Nat.reduceMul,Nat.reduceAdd] at h11 h13 h31 h33
    linarith only [h11,h13,h31,h33]
  have eq (r : Field n M) : (∑ i,B i r)^2*W r=∑ i,∑ j,F i j r := by
    simp only [F,pow_two,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
  change (∫ r,(∑ i,B i r)^2*W r)≤_
  simp_rw [eq]; rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hi i j))]
  simp_rw [integral_finset_sum _ (fun j _ => hi _ j)]
  apply (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hle i j))).trans
  exact positive_row_estimate c A _ (replicaKernel_nonneg hν hg hε s) (replicaKernel_symmetric s)
    (original_replica_row_bound hν hg hε s hε1)

end
end SlabHeat3D
