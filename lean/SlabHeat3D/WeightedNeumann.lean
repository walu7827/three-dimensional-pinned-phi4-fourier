import SlabHeat3D.WeightedRows

namespace SlabHeat3D
open Finset Matrix Filter
open scoped Matrix Real Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (d : ι → ι → ℝ) (tri : ∀ i j k,d i k≤d i j+d j k)
variable {a : ℝ} (ha : 0≤a)

/-- Exact finite expansion. The remainder always contains the full inverse. -/
theorem neumann_with_remainder {G D T : Matrix ι ι ℝ} (e : G=D+T*G) (k : ℕ) :
    G=(∑ l ∈ Finset.range k,T^l*D)+T^k*G := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ,pow_succ,Matrix.mul_assoc,add_assoc,←mul_add,←e]
    exact ih

omit [DecidableEq ι] in
private theorem weighted_row_sum (F : ℕ → Matrix ι ι ℝ) (k : ℕ) (i : ι) :
    weightedRow d a (∑ l ∈ Finset.range k,F l) i=
      ∑ l ∈ Finset.range k,weightedRow d a (F l) i := by
  simp only [weightedRow,Matrix.sum_apply,Finset.sum_mul]
  exact Finset.sum_comm

include tri ha in
/-- The last term is bounded by q^k times a finite, possibly size-dependent
row sum. It vanishes on each fixed slab before taking the uniform bound. -/
theorem weighted_neumann_bound {G D T : Matrix ι ι ℝ}
    (e : G=D+T*G) (hg : ∀ i j,0≤G i j) (hd : ∀ i j,0≤D i j) (ht : ∀ i j,0≤T i j)
    {q b : ℝ} (hq : 0≤q) (hq' : q<1) (hb : 0≤b)
    (step : ∀ i,weightedRow d a T i≤q) (base : ∀ i,weightedRow d a D i≤b)
    (i : ι) : weightedRow d a G i≤b/(1-q) := by
  let R := ∑ j,weightedRow d a G j
  have nr (j) := weighted_row_nonneg (a:=a) d G hg j
  have hr : 0≤R := Finset.sum_nonneg (fun j _ => nr j)
  have upper (j) : weightedRow d a G j≤R :=
    Finset.single_le_sum (fun l _ => nr l) (Finset.mem_univ j)
  have small := tendsto_pow_atTop_nhds_zero_of_lt_one hq hq'
  have lim : Tendsto (fun k : ℕ => b/(1-q)+q^k*R) atTop (𝓝 (b/(1-q))) := by
    simpa using (small.mul_const R).const_add (b/(1-q))
  apply ge_of_tendsto lim
  apply Filter.Eventually.of_forall
  intro k
  rw [neumann_with_remainder e k,weighted_row_add,weighted_row_sum]
  apply add_le_add _ (weighted_power_tail d tri ha ht hg hq hr step upper k i)
  apply (Finset.sum_le_sum (fun l _ => weighted_power_tail d tri ha ht hd hq hb step base l i)).trans
  rw [←Finset.sum_mul,le_div_iff₀ (sub_pos.mpr hq')]
  have h := geom_sum_mul_neg q k
  have t := mul_nonneg (pow_nonneg hq k) hb
  linarith only [congrArg (fun x => x*b) h,t]


end
end SlabHeat3D
