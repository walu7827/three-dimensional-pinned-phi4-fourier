import SlabHeat3D.ShortTimeScales
namespace SlabHeat3D
open Finset MeasureTheory Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Topology NNReal ComplexConjugate
open Filter

def shortWindows (T R : ℝ) : ℕ → ℝ
  | 0 => T
  | _+1 => R

theorem short_product (T R ε : ℝ) (i : ℕ) :
    qProduct ε (shortWindows T R) (i+1)=(ε*Real.sqrt R)^i := by
  induction i with
  | zero => simp [qProduct]
  | succ i ih =>
    unfold qProduct at *
    rw [prod_range_succ,ih,if_neg (Nat.succ_ne_zero _),shortWindows,pow_succ]

theorem short_windows_total (B : ℝ) {δ : ℝ} (hd : 0<δ) (m : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      (∑ i ∈ (range (m+1)).erase 0,shortWindows (B*n) (shortDuration δ n) i)≤n := by
  filter_upwards [sublinear_duration (by linarith : 1-δ/2<1)
    (by positivity : 0<1/((m:ℝ)+1))] with n h
  rw [sum_erase_eq_sub (mem_range.mpr (Nat.succ_pos m)),sum_range_succ',add_sub_cancel_right]
  simp only [shortWindows,sum_const,card_range,nsmul_eq_mul]
  rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)] at h
  unfold shortDuration
  nlinarith [Real.rpow_nonneg (Nat.cast_nonneg (α:=ℝ) n) (1-δ/2)]

theorem fixed_degree_small (C H : ℝ) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop,∀ ε : ℝ,ε*Real.sqrt n≤H →
      ε*Real.exp (C*(((2*k+4:ℕ):ℝ)+1)^4)≤1/10 := by
  let z := Real.exp (C*(((2*k+4:ℕ):ℝ)+1)^4)
  have zp : 0<z := Real.exp_pos _
  filter_upwards [growing_coupling_small (by positivity : 0<(1/10)/z) H] with n h
  exact fun ε e => (le_div_iff₀ zp).mp (h ε e)

theorem short_factors {n : ℕ} (hn : 0<n) {δ H ε D : ℝ}
    (pos : 0<δ) (he : 0≤ε) (scale : ε*Real.sqrt n≤H)
    (size : D≤Real.sqrt (shortEnd δ n)) :
    D/Real.sqrt (shortDuration δ n)≤shortRatio δ n ∧
    ε*Real.sqrt (shortDuration δ n)≤H*shortRatio δ n ∧ ε*D≤H*shortRatio δ n := by
  obtain ⟨a,b⟩ := short_scale_identities hn δ
  have q : ε*Real.sqrt (shortDuration δ n)≤H*shortRatio δ n := by
    rw [b,←mul_assoc]
    exact mul_le_mul_of_nonneg_right scale (by unfold shortRatio; positivity)
  refine ⟨(div_le_div_of_nonneg_right size (Real.sqrt_nonneg _)).trans_eq a,q,?_⟩
  have u : shortEnd δ n≤shortDuration δ n :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1:ℝ)≤n) (by linarith)
  exact (mul_le_mul_of_nonneg_left (size.trans (Real.sqrt_le_sqrt u)) he).trans q

end
end SlabHeat3D
