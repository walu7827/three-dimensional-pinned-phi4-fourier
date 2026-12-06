import SlabHeat3D.DensityWindows
namespace SlabHeat3D
open Finset MeasureTheory Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Topology NNReal ComplexConjugate
open Filter

/-- R20 (179). U is the support of the first test. Its ambient
interval is still [0,Bn], so the true source horizon never changes. -/
def shortEnd (δ : ℝ) (n : ℕ) := (n:ℝ)^(1-δ)
def shortDuration (δ : ℝ) (n : ℕ) := (n:ℝ)^(1-δ/2)
def shortRatio (δ : ℝ) (n : ℕ) := (n:ℝ)^(-(δ/4))

theorem density_cut_short (n : ℕ) : densityCut n=shortEnd (1/10) n := by
  norm_num [densityCut,shortEnd]

theorem negative_power_zero {e : ℝ} (h : e<0) :
    Tendsto (fun n : ℕ => (n:ℝ)^e) atTop (𝓝 0) := by
  simpa only [neg_neg] using
    (tendsto_rpow_neg_atTop (neg_pos.mpr h)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))

theorem short_ratio_zero {δ : ℝ} (hd : 0<δ) : Tendsto (shortRatio δ) atTop (𝓝 0) :=
  negative_power_zero (by linarith : -(δ/4)<0)

theorem sublinear_duration {r B : ℝ} (hr : r<1) (hb : 0<B) :
    ∀ᶠ n : ℕ in atTop,(n:ℝ)^r≤B*n := by
  filter_upwards [eventually_gt_atTop 0,(negative_power_zero (sub_neg.mpr hr)).eventually
    (gt_mem_nhds hb)] with n hn h
  change (n:ℝ)^(r-1)<B at h
  rw [Real.rpow_sub (by positivity : (0:ℝ)<n),Real.rpow_one] at h
  exact (div_lt_iff₀ (by positivity : (0:ℝ)<n)).mp h |>.le

theorem short_duration_one {n : ℕ} (hn : 0<n) {δ : ℝ} (h : δ<1) :
    1≤shortDuration δ n :=
  Real.one_le_rpow (by exact_mod_cast hn : (1:ℝ)≤n) (by linarith)

theorem short_scale_identities {n : ℕ} (hn : 0<n) (δ : ℝ) :
    Real.sqrt (shortEnd δ n)/Real.sqrt (shortDuration δ n)=shortRatio δ n ∧
    Real.sqrt (shortDuration δ n)=Real.sqrt n*shortRatio δ n := by
  have p : (0:ℝ)<n := by positivity
  unfold shortEnd shortDuration shortRatio
  simp only [Real.sqrt_eq_rpow,←Real.rpow_mul p.le,←Real.rpow_sub p,←Real.rpow_add p]
  constructor <;> congr 1 <;> ring

theorem short_final_power {n : ℕ} (hn : 0<n) (δ H : ℝ) (m : ℕ) :
    Real.sqrt (shortEnd δ n)*(H*shortRatio δ n)^m=
      H^m*(n:ℝ)^((1-δ)/2-δ/4*m) := by
  have p : (0:ℝ)<n := by positivity
  unfold shortEnd shortRatio
  rw [Real.sqrt_eq_rpow,←Real.rpow_mul p.le,mul_pow,mul_left_comm,
    ←Real.rpow_mul_natCast p.le,←Real.rpow_add p]
  congr 2
  ring

end
end SlabHeat3D
