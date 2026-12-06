import SlabHeat3D.GrowingLastTerm
namespace SlabHeat3D
open Finset MeasureTheory Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Topology NNReal ComplexConjugate
open Filter Asymptotics

/-- Common summable sequence for both terms in the brackets of (184).
The exponent is exactly (a_l - A'_{l-1}) / 2, including small l. -/
def growingMajorant (c H : ℝ) (i : ℕ) :=
  layerFactor c (i+2)*H^(i+2)*Real.exp ((windowExponent i-windowTotal i)/2)

theorem growing_majorant_nonneg (c : ℝ) {H : ℝ} (hp : 0≤H) (i : ℕ) :
    0≤growingMajorant c H i :=
  mul_nonneg (mul_nonneg (layer_factor_pos _ _).le (pow_nonneg hp _)) (Real.exp_pos _).le

theorem window_gap (i : ℕ) :
    windowExponent i-windowTotal i=5-3*windowRatio^i := by
  rw [window_total_exact,windowExponent]; ring

theorem growing_majorant_exp (c : ℝ) {H : ℝ} (hp : 0<H) (i : ℕ) :
    growingMajorant c H i=Real.exp
      (c*((i:ℝ)+3)^6+((i:ℝ)+2)*Real.log H+(5-3*windowRatio^i)/2) := by
  rw [growingMajorant,layerFactor,window_gap,show H^(i+2)=
    Real.exp (((i+2:ℕ):ℝ)*Real.log H) by rw [Real.exp_nat_mul,Real.exp_log hp] ,
    ←Real.exp_add,←Real.exp_add]
  congr 1
  push_cast
  ring

theorem growing_majorant_summable (c : ℝ) {H : ℝ} (hp : 1≤H) :
    Summable (growingMajorant c H) := by
  have pos := zero_lt_one.trans_le hp
  have g := summable_geometric_of_norm_lt_one (x:=Real.exp (-1))
    (by rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_lt_one_iff]; norm_num)
  apply Summable.of_norm_bounded_eventually g
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [window_polynomial_small 6 c (by norm_num : (0:ℝ)<1/2),
    window_polynomial_small 1 (Real.log H+1) (by norm_num : (0:ℝ)<1/2)] with i a b
  rw [Real.norm_eq_abs,abs_of_nonneg (growing_majorant_nonneg c pos.le i),
    growing_majorant_exp c pos,←Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  rw [pow_one] at b
  linarith [Real.log_nonneg hp,pow_pos window_ratio_pos i]

theorem growing_majorant_tail (c H : ℝ) :
    Tendsto (fun j : ℕ => ∑' i,growingMajorant c H (i+j)) atTop (𝓝 0) :=
  tendsto_sum_nat_add _

end
end SlabHeat3D
