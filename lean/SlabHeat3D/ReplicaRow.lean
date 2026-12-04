import SlabHeat3D.ReplicaWard
namespace SlabHeat3D
open MeasureTheory
open scoped BigOperators
noncomputable section
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (s : Field n M)
local notation "m" => replicaMoment ν g ε s

def replicaPartition (ν g ε : ℝ) (s : Field n M) := ∫ r,replicaWeight ν g ε s r

def replicaKernel (ν g ε : ℝ) (s : Field n M) (i j : Site n M) :=
  ν^2*(ν^2*replicaMoment ν g ε s i j 1 1+ε*replicaMoment ν g ε s i j 1 3)+
  ε*(ν^2*replicaMoment ν g ε s i j 3 1+ε*replicaMoment ν g ε s i j 3 3)

private theorem moment_swap (i j : Site n M) (k l : ℕ) : m i j k l=m j i l k := by
  unfold replicaMoment; simp_rw [mul_comm (_^k) (_^l)]

theorem replicaKernel_symmetric (i j : Site n M) : replicaKernel ν g ε s i j=replicaKernel ν g ε s j i := by
  unfold replicaKernel; simp_rw [moment_swap (ν:=ν) (ε:=ε) (g:=g) s i j]; ring

include hν hg hε in
theorem replicaKernel_nonneg (i j : Site n M) : 0≤replicaKernel ν g ε s i j := by
  have h (a b : ℕ) : 0≤m i j (2*a+1) (2*b+1) := original_replica_odd_pair hν hg hε s i j a b
  have h11 := h 0 0; have h13 := h 0 1; have h31 := h 1 0; have h33 := h 1 1
  change 0≤m i j 1 1 at h11; change 0≤m i j 1 3 at h13; change 0≤m i j 3 1 at h31; change 0≤m i j 3 3 at h33
  unfold replicaKernel; positivity

include hν hg hε in
/-- Summation of all odd pair correlations costs no volume factor. This
is an inequality for the original replicated density at every midpoint. -/
theorem original_replica_row_bound (hε1 : ε≤1) (i : Site n M) :
    ∑ j,replicaKernel ν g ε s i j ≤
      ((ν^2+3/(2*ν^2))/2)*replicaPartition ν g ε s := by
  let Z := replicaPartition ν g ε s
  let S := fun (a : ℕ) j => ν^2*m i j a 1+ε*m i j a 3
  have hz : m i i 0 0=Z := by simp [Z,replicaMoment,replicaPartition]
  have hp : m i i 1 1=m i i 2 0 := by simp [replicaMoment,pow_two]
  have h0 (j) (a b : ℕ) : 0≤m i j (2*a+1) (2*b+1) := original_replica_odd_pair hν hg hε s i j a b
  have ha (k : ℕ) : 2*∑ j,S (2*k+1) j ≤ ((2*k:ℕ)+1:ℝ)*m i i (2*k) 0 := by
    have e := replica_power_ward hν hg hε s i (2*k)
    rw [←e]
    apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by norm_num)
    dsimp only [S]
    apply add_le_add _ le_rfl
    apply mul_le_mul_of_nonneg_right _ (h0 j k 0)
    have h := mul_nonneg hε (sq_nonneg (s j)); linarith only [h]
  have hn (j) : 0≤S 1 j := add_nonneg (mul_nonneg (sq_nonneg _) (h0 j 0 0)) (mul_nonneg hε (h0 j 0 1))
  have hi : ν^2*m i i 2 0 ≤ ∑ j,S 1 j := by
    apply le_trans _ (Finset.single_le_sum (s:=Finset.univ) (f:=S 1) (fun j _ => hn j) (Finset.mem_univ i))
    dsimp only [S]; rw [hp]; exact le_add_of_nonneg_right (mul_nonneg hε (h0 i 0 1))
  have h1 := ha 0; have h3 := ha 1
  norm_num only [Nat.reduceMul,Nat.reduceAdd,Nat.cast_ofNat,zero_add,Nat.cast_zero,Nat.cast_one,one_mul] at h1 h3
  rw [hz] at h1
  have h2 : m i i 2 0≤Z/(2*ν^2) := by apply (le_div_iff₀ (by positivity)).mpr; nlinarith only [hi,h1]
  have hR : 0≤m i i 2 0 := by rw [←hp]; exact h0 i 0 0
  have hr : ε*m i i 2 0≤Z/(2*ν^2) := (mul_le_of_le_one_left hR hε1).trans h2
  have hs : (∑ j,replicaKernel ν g ε s i j)=ν^2*∑ j,S 1 j+ε*∑ j,S 3 j := by
    change (∑ j,(ν^2*S 1 j+ε*S 3 j))=_
    rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
  rw [hs]; change _≤((ν^2+3/(2*ν^2))/2)*Z
  have H1 := mul_le_mul_of_nonneg_left h1 (sq_nonneg ν)
  have H3 := mul_le_mul_of_nonneg_left h3 hε
  calc
    _≤(ν^2*Z+3*(ε*m i i 2 0))/2 := by linarith only [H1,H3]
    _≤(ν^2*Z+3*(Z/(2*ν^2)))/2 := by linarith only [hr]
    _=_ := by ring

end
end SlabHeat3D
