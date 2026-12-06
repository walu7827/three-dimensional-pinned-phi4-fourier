import SlabHeat3D.GrowingDurations
import SlabHeat3D.DegreeSmallness
namespace SlabHeat3D
open Finset MeasureTheory Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Topology NNReal ComplexConjugate
open Filter Asymptotics

theorem growing_product (B ε : ℝ) (n i : ℕ) :
    qProduct ε (growingWindows B n) (i+1)=
      (ε*Real.sqrt n)^i*Real.exp (-windowTotal i/2) := by
  induction i with
  | zero => simp [qProduct,windowTotal]
  | succ i ih =>
    unfold qProduct at *
    rw [prod_range_succ,ih,if_neg (Nat.succ_ne_zero _),growing_sqrt,
      window_total_step,show -(windowTotal i+windowExponent i)/2=
        -windowTotal i/2+ -windowExponent i/2 by ring,Real.exp_add,pow_succ]
    ring

theorem growing_product_le (B : ℝ) {n : ℕ} {ε H : ℝ} (he : 0≤ε)
    (scale : ε*Real.sqrt n≤H) (i : ℕ) :
    qProduct ε (growingWindows B n) (i+1)≤H^i*Real.exp (-windowTotal i/2) := by
  rw [growing_product]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) scale _) (Real.exp_pos _).le

/-- In (185) the entire overhead above n^(-3/4) is subpolynomial. -/
def lastLogCost (c H : ℝ) (n : ℕ) :=
  c*((windowCount n:ℝ)+3)^6+(windowCount n:ℝ)*Real.log H

def lastRatio (c H : ℝ) (n : ℕ) :=
  Real.exp (lastLogCost c H n-(1/4:ℝ)*Real.log n)

theorem last_log_small (c H : ℝ) :
    lastLogCost c H =o[atTop] (fun n => Real.log n) := by
  have h : (fun n => (windowCount n:ℝ)*Real.log H) =o[atTop] (fun n => Real.log n) := by
    apply isLittleO_iff.mpr
    intro δ hp
    filter_upwards [cutoff_polynomial_small 1 |Real.log H| hp] with n e
    rw [pow_one] at e
    simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (windowCount n))]
    exact le_trans (by nlinarith [abs_nonneg (Real.log H)] :
      (windowCount n:ℝ)*|Real.log H|≤δ*Real.log n)
      (mul_le_mul_of_nonneg_left (le_abs_self _) hp.le)
  exact (cutoff_little_o 6 c).add h

theorem last_ratio_zero (c H : ℝ) : Tendsto (lastRatio c H) atTop (𝓝 0) :=
  log_discount (last_log_small c H) (by norm_num : (0:ℝ)<1/4)

theorem last_ratio_identity (c : ℝ) {H : ℝ} (hp : 0<H) {n : ℕ} (hn : 0<n) :
    layerFactor c (windowCount n+1+1)*H^windowCount n*(n:ℝ)^(-(3:ℝ)/4)=
      lastRatio c H n/Real.sqrt n := by
  rw [Real.rpow_def_of_pos (by positivity : (0:ℝ)<n),sqrt_nat_exp hn,
    show H^windowCount n=Real.exp ((windowCount n:ℝ)*Real.log H) by
      rw [Real.exp_nat_mul,Real.exp_log hp] ,layerFactor,lastRatio,lastLogCost,
    ←Real.exp_add,←Real.exp_add,←Real.exp_sub]
  congr 1
  push_cast
  ring

/-- R21 (185) with the true first weight size d still arbitrary.
The right-hand factor tends to zero independently of that weight. -/
theorem growing_last_term (B c : ℝ) {n : ℕ} (hn : 0<n) {ε H d : ℝ}
    (he : 0≤ε) (hp : 0<H) (scale : ε*Real.sqrt n≤H) (hd : 0≤d) :
    layerFactor c (windowCount n+1+1)*d*qProduct ε (growingWindows B n) (windowCount n+1)≤
      d/Real.sqrt n*lastRatio c H n := by
  have h := window_reaches n
  unfold windowTarget at h
  have e : Real.exp (-windowTotal (windowCount n)/2)≤(n:ℝ)^(-(3:ℝ)/4) := by
    rw [Real.rpow_def_of_pos (by positivity : (0:ℝ)<n)]
    exact Real.exp_le_exp.mpr (by linarith)
  have p := layer_factor_pos c (windowCount n+1+1)
  apply (mul_le_mul_of_nonneg_left ((growing_product_le B he scale (windowCount n)).trans
    (mul_le_mul_of_nonneg_left e (pow_nonneg hp.le _))) (mul_nonneg p.le hd)).trans_eq
  have eq := congrArg (fun x : ℝ => d*x) (last_ratio_identity c hp hn)
  dsimp only at eq
  rw [div_eq_mul_inv] at eq ⊢
  linear_combination eq

end
end SlabHeat3D
