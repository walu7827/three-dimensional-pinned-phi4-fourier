import SlabHeat3D.BalanceDistance
import SlabHeat3D.PlaneFluctuation
namespace SlabHeat3D
open Finset MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal Real Topology Interval ComplexConjugate InnerProductSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8192

variable {n M : ℕ} [NeZero M] {ν ε : ℝ}
local notation "Ω" => PreparedSample n M
local notation "μ₀" => preparedLaw n M ν 1 ε
local notation "X" => microPath ν 1 ε 0
local notation "Q" => fun (t : ℝ≥0) (z : Ω) => recordQ ν 1 ε t (X z)
variable (p : 0<ν) (a : 0≤ε) (hn : 0<n)
include p a hn
open private norm_realization from SlabHeat3D.PlaneFluctuation

/-- R25 after (232), in the original preparation, prior to dividing by
area. The increment has the exact second moment of the shorter record. -/
theorem heat_increment233 {s t : ℝ≥0} (h : s<t) :
    (∫ z,(Q t z-Q s z)^2 ∂μ₀)=∫ z,(Q (t-s) z)^2 ∂μ₀ := by
  have m := (equilibrium_heat_fluctuation (M:=M) p zero_le_one a hn (tsub_pos_of_lt h)).1
  rw [←(restart_equilibrium p zero_le_one a hn s).integral_comp
    m.integrable_sq.aestronglyMeasurable]
  apply integral_congr_ae
  have h₁ := balance_restart (n:=n) (M:=M) p zero_le_one a true s (t-s)
  have h₂ := balance_restart (n:=n) (M:=M) p zero_le_one a false s (t-s)
  rw [add_tsub_cancel_of_le h.le] at h₁ h₂
  filter_upwards [h₁,h₂] with z r u
  simp only [bathBalance,if_true,Bool.false_eq_true,if_false] at r u
  simp only [Function.comp_apply]
  congr 1
  linarith only [r,u]

theorem root_increment233 {s t : ℝ≥0} (hs : 0<s) (h : s<t) :
    |Real.sqrt (∫ z,(Q t z)^2 ∂μ₀)-Real.sqrt (∫ z,(Q s z)^2 ∂μ₀)| ≤
      Real.sqrt (((t:ℝ)-s)*area M) := by
  have ht := (equilibrium_heat_fluctuation (M:=M) p zero_le_one a hn (hs.trans h)).1
  have hu := (equilibrium_heat_fluctuation (M:=M) p zero_le_one a hn hs).1
  have e : ‖ht.toLp _-hu.toLp _‖^2=∫ z,(Q t z-Q s z)^2 ∂μ₀ := by
    rw [←real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (ht.toLp _) (hu.toLp _),ht.coeFn_toLp,hu.coeFn_toLp]
      with z hz ha hb
    rw [hz,Pi.sub_apply,ha,hb,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
  rw [heat_increment233 p a hn h] at e
  have v := (equilibrium_heat_fluctuation (M:=M) p zero_le_one a hn (tsub_pos_of_lt h)).2.2.2.2
  rw [←NNReal.coe_sub h.le]
  rw [←norm_realization ht,←norm_realization hu]
  refine (abs_norm_sub_norm_le ..).trans ?_
  rw [←Real.sqrt_sq (norm_nonneg (ht.toLp _-hu.toLp _)),e,←v]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _))

end
end SlabHeat3D
