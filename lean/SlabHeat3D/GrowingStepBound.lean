import SlabHeat3D.SummableLayerWeights
namespace SlabHeat3D
open Finset MeasureTheory Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Topology NNReal ComplexConjugate
open Filter Asymptotics

theorem growing_read_factor (B : ℝ) (n i : ℕ) (d : ℝ) :
    d/Real.sqrt (growingWindows B n (i+1))=
      d/Real.sqrt n*Real.exp (windowExponent i/2) := by
  rw [growing_sqrt,neg_div,Real.exp_neg]
  simp only [div_eq_mul_inv,mul_inv,inv_inv,mul_assoc]

theorem growing_product_step (B : ℝ) {n : ℕ} {ε H : ℝ} (he : 0≤ε)
    (scale : ε*Real.sqrt n≤H) (i : ℕ) :
    qProduct ε (growingWindows B n) (i+2)≤H*qProduct ε (growingWindows B n) (i+1) := by
  have p : 0≤qProduct ε (growingWindows B n) (i+1) := by rw [growing_product]; positivity
  have a : 0≤windowExponent i := mul_nonneg (by norm_num) (pow_pos window_ratio_pos i).le
  have e : ε*Real.sqrt (growingWindows B n (i+1))≤H := by
    rw [growing_sqrt,←mul_assoc]
    exact (mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (by linarith))).trans scale
  conv_lhs => unfold qProduct; rw [prod_range_succ,if_neg (Nat.succ_ne_zero _),mul_comm]
  exact mul_le_mul_of_nonneg_right e p

theorem scaled_first_weight {n : ℕ} (hn : 0<n) {ε H d : ℝ}
    (scale : ε*Real.sqrt n≤H) (hd : 0≤d) : ε*d≤H*(d/Real.sqrt n) := by
  rw [←mul_div_assoc,le_div_iff₀ (by positivity : 0<Real.sqrt n)]
  exact (show ε*d*Real.sqrt n=ε*Real.sqrt n*d by ring).le.trans
    (mul_le_mul_of_nonneg_right scale hd)

/-- A single summable bound works for the average and all three
parts of the generator error, uniformly in the stopping depth. -/
theorem growing_step_bound (B c : ℝ) {n : ℕ} (hn : 0<n) {ε H a d : ℝ}
    (he : 0≤ε) (hp : 1≤H) (scale : ε*Real.sqrt n≤H)
    (ha : 0≤a) (hd : 0≤d) (i : ℕ) :
    let R := growingWindows B n
    layerFactor c (i+2)*(d/Real.sqrt (R (i+1))*qProduct ε R (i+1)+
      (a+d/Real.sqrt (R (i+1))+ε*d)*qProduct ε R (i+2))≤
      3*growingMajorant c H i*(a+d/Real.sqrt n) := by
  intro R
  let z := d/Real.sqrt n
  let e := Real.exp (windowExponent i/2)
  let q := qProduct ε R (i+1)
  have zp : 0≤z := by unfold z; positivity
  have ep : 1≤e := Real.one_le_exp_iff.mpr
    (div_nonneg (mul_nonneg (by norm_num) (pow_pos window_ratio_pos i).le) (by norm_num))
  have qp : 0≤q := by unfold q R; rw [growing_product]; positivity
  have h := zero_le_one.trans hp
  have ae : a+z*e≤(a+z)*e := by nlinarith
  have de := scaled_first_weight hn scale hd
  change ε*d≤H*z at de
  have ze : z≤(a+z)*e := by nlinarith
  have u : 0≤(a+z)*e := by linarith
  have b : a+z*e+ε*d≤2*H*((a+z)*e) := by
    linarith [mul_le_mul_of_nonneg_left ze h,mul_le_mul_of_nonneg_right hp u]
  have v : z*e≤H^2*((a+z)*e) := by
    have t := mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=2) hp) u
    linarith
  rw [growing_read_factor]
  have r := mul_le_mul b (growing_product_step B he scale i)
    (by rw [growing_product]; positivity) (by positivity)
  have t : z*e*q+(a+z*e+ε*d)*qProduct ε R (i+2)≤3*H^2*((a+z)*e)*q := by
    change (a+z*e+ε*d)*qProduct ε R (i+2)≤2*H*((a+z)*e)*(H*q) at r
    linarith only [mul_le_mul_of_nonneg_right v qp,r]
  have y := t.trans (mul_le_mul_of_nonneg_left (growing_product_le B he scale i) (by positivity))
  apply (mul_le_mul_of_nonneg_left y (layer_factor_pos c (i+2)).le).trans_eq
  rw [growingMajorant,show (windowExponent i-windowTotal i)/2=
    windowExponent i/2+ -windowTotal i/2 by ring,Real.exp_add,pow_add]
  unfold z e
  ring

end
end SlabHeat3D
