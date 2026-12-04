import SlabHeat3D.SlabGreenComparison

namespace SlabHeat3D
open Finset Matrix Filter
open scoped Matrix Real Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (d : ι → ι → ℝ) (tri : ∀ i j k,d i k≤d i j+d j k)
variable {a : ℝ} (ha : 0≤a)

def weightedRow (d : ι → ι → ℝ) (a : ℝ) (A : Matrix ι ι ℝ) (i : ι) :=
  ∑ j,A i j*Real.exp (a*d i j)

omit [DecidableEq ι] in
theorem weighted_row_nonneg (A : Matrix ι ι ℝ) (h : ∀ i j,0≤A i j) (i : ι) :
    0≤weightedRow d a A i :=
  Finset.sum_nonneg fun j _ => mul_nonneg (h i j) (Real.exp_pos _).le

omit [DecidableEq ι] in
theorem weighted_row_add (A B : Matrix ι ι ℝ) (i : ι) :
    weightedRow d a (A+B) i=weightedRow d a A i+weightedRow d a B i := by
  simp [weightedRow,add_mul,Finset.sum_add_distrib]

omit [DecidableEq ι] in
include tri ha in
theorem weighted_row_mul {A B : Matrix ι ι ℝ}
    (hA : ∀ i j,0≤A i j) (hB : ∀ i j,0≤B i j)
    {b : ℝ} (hb : ∀ i,weightedRow d a B i≤b) (i : ι) :
    weightedRow d a (A*B) i≤weightedRow d a A i*b := by
  unfold weightedRow
  simp only [Matrix.mul_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j _
  apply le_trans _ (mul_le_mul_of_nonneg_left (hb j)
    (mul_nonneg (hA i j) (Real.exp_pos _).le))
  rw [weightedRow,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  have t := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (tri i j k) ha)
  rw [mul_add,Real.exp_add] at t
  exact (mul_le_mul_of_nonneg_left t (mul_nonneg (hA i j) (hB j k))).trans_eq (by ring)

theorem nonnegative_matrix_power {T : Matrix ι ι ℝ} (ht : ∀ i j,0≤T i j) (k : ℕ) :
    ∀ i j,0≤(T^k) i j := by
  induction k with
  | zero => intro i j; simp [Matrix.one_apply]; split <;> norm_num
  | succ k ih =>
    intro i j
    rw [pow_succ,Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ => mul_nonneg (ih i l) (ht l j)

include tri ha in
theorem weighted_power_tail {T B : Matrix ι ι ℝ}
    (ht : ∀ i j,0≤T i j) (hB : ∀ i j,0≤B i j)
    {q b : ℝ} (hq : 0≤q) (hb : 0≤b)
    (step : ∀ i,weightedRow d a T i≤q) (base : ∀ i,weightedRow d a B i≤b)
    (k : ℕ) (i : ι) : weightedRow d a (T^k*B) i≤q^k*b := by
  induction k generalizing i with
  | zero => simpa using base i
  | succ k ih =>
    have hn (j l) : 0≤(T^k*B) j l :=
      Finset.sum_nonneg fun m _ => mul_nonneg (nonnegative_matrix_power ht k j m) (hB m l)
    rw [pow_succ',mul_assoc,pow_succ',mul_assoc]
    exact (weighted_row_mul d tri ha ht hn ih i).trans
      (mul_le_mul_of_nonneg_right (step i) (by positivity))


end
end SlabHeat3D
