import SlabHeat3D.GrowingCutoff
namespace SlabHeat3D
open Finset MeasureTheory Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Topology NNReal ComplexConjugate
open Filter Asymptotics

def growingWindows (B : ℝ) (n : ℕ) : ℕ → ℝ
  | 0 => B*n
  | i+1 => n*Real.exp (-windowExponent i)

theorem window_exponential_le (i : ℕ) :
    Real.exp (-windowExponent i)≤(1/3:ℝ)*(5/9:ℝ)^i := by
  have a := one_add_mul_le_pow (by norm_num : (-2:ℝ)≤2/5) i
  rw [show (1:ℝ)+2/5=windowRatio by norm_num [windowRatio] ] at a
  have b : -windowExponent i≤ -2+(i:ℝ)*(-(4/5:ℝ)) := by unfold windowExponent; linarith
  refine (Real.exp_le_exp.mpr b).trans ?_
  rw [Real.exp_add,Real.exp_nat_mul,Real.exp_neg,Real.exp_neg]
  apply mul_le_mul _ (pow_le_pow_left₀ (by positivity) _ _) (by positivity) (by positivity)
  · rw [inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp 2]
  · rw [inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (4/5)]

theorem window_sum_lt (m : ℕ) : (∑ i ∈ range m,Real.exp (-windowExponent i))<1 := by
  apply lt_of_le_of_lt (sum_le_sum fun i _ => window_exponential_le i)
  rw [←mul_sum,geom_sum_eq (by norm_num : (5/9:ℝ)≠1)]
  rw [show (5/9:ℝ)-1= -4/9 by norm_num]
  linarith [pow_nonneg (by norm_num : (0:ℝ)≤5/9) m]

theorem growing_total (B : ℝ) (n m : ℕ) :
    (∑ i ∈ (range (m+1)).erase 0,growingWindows B n i)≤n := by
  rw [sum_erase_eq_sub (mem_range.mpr (Nat.succ_pos m)),sum_range_succ',add_sub_cancel_right]
  simp only [growingWindows,←mul_sum]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (window_sum_lt m).le

theorem growing_antitone (B : ℝ) (n m : ℕ) :
    AntitoneOn (growingWindows B n) (Set.Ico 1 m) := by
  rintro (_|i) hi (_|j) hj le
  · exact False.elim (by have := hi.1; omega)
  · exact False.elim (by have := hi.1; omega)
  · exact False.elim (by have := hj.1; omega)
  · simp only [growingWindows,windowExponent]
    have := pow_le_pow_right₀ window_ratio_gt.le (Nat.le_of_succ_le_succ le)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (Nat.cast_nonneg _)

/-- Every used interval, including the last one, is at least
exp(-2) n^(2/5). This is where minimality matters. -/
theorem growing_duration_lower (B : ℝ) {n i : ℕ} (hn : 0<n) (h : i<windowCount n) :
    Real.exp (-2)*(n:ℝ)^((2:ℝ)/5)≤growingWindows B n (i+1) := by
  have p : (0:ℝ)<n := by positivity
  rw [growingWindows,Real.rpow_def_of_pos p,←Real.exp_add,
    show (n:ℝ)*Real.exp (-windowExponent i)=Real.exp (Real.log n-windowExponent i) by
      rw [sub_eq_add_neg,Real.exp_add,Real.exp_log p] ]
  exact Real.exp_le_exp.mpr (by linarith [used_exponent_le h])

theorem growing_durations (B : ℝ) :
    ∀ᶠ n : ℕ in atTop,∀ i ∈ Set.Ico 1 (windowCount n+1),1≤growingWindows B n i := by
  filter_upwards [eventually_gt_atTop 0,natural_log_top.eventually (eventually_ge_atTop 5)]
    with n hn h
  rintro (_|i) hi
  · have := hi.1; omega
  apply le_trans _ (growing_duration_lower B hn (Nat.lt_of_succ_lt_succ hi.2))
  rw [Real.rpow_def_of_pos (by positivity : (0:ℝ)<n),←Real.exp_add]
  exact Real.one_le_exp_iff.mpr (by linarith)

theorem growing_sqrt (B : ℝ) (n i : ℕ) :
    Real.sqrt (growingWindows B n (i+1))=
      Real.sqrt n*Real.exp (-windowExponent i/2) := by
  rw [growingWindows,Real.sqrt_mul (Nat.cast_nonneg _),Real.exp_half]

end
end SlabHeat3D
