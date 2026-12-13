import SlabHeat3D.Crossing233Increment
namespace SlabHeat3D
open Finset MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal Real Topology Interval ComplexConjugate InnerProductSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8192

/-- Actual finite-time temperature derivative per unit area and time. -/
def flux233 (n M : ℕ) [NeZero M] (ν ε T : ℝ) :=
  deriv (meanPhysicalHeat n M ν 1 ε T.toNNReal) 0 / (area M*T)

variable {n M : ℕ} [NeZero M] {ν ε : ℝ}
local notation "Ω" => PreparedSample n M
local notation "μ₀" => preparedLaw n M ν 1 ε
local notation "Q" => fun (t : ℝ≥0) (z : Ω) => recordQ ν 1 ε t (microPath ν 1 ε 0 z)
local notation "V" => flux233 n M ν ε
variable (p : 0<ν) (a : 0≤ε) (hn : 0<n)
include p a hn

theorem flux233_eq {T : ℝ} (ht : 0<T) :
    V T=(∫ z,(Q T.toNNReal z)^2 ∂μ₀)/(2*area M*T) ∧ V T ∈ Icc (0:ℝ) (1/2) := by
  have e := physical_net_heat_response (M:=M) p zero_le_one a hn (Real.toNNReal_pos.mpr ht)
  dsimp only at e
  rw [Real.coe_toNNReal _ ht.le] at e
  unfold flux233
  simpa only [Real.coe_toNNReal _ ht.le] using e

theorem flux233_corr {T : ℝ} (ht : 0<T) :
    V T = 1/2 - (1/area M)*∫ u in (0:ℝ)..T,(1-u/T)*sourceCorrelation n M ν 1 ε u := by
  rw [(flux233_eq p a hn ht).1]
  simpa only [Real.coe_toNNReal _ ht.le] using
    equilibrium_V_correlation (M:=M) p zero_le_one a hn (Real.toNNReal_pos.mpr ht)

theorem flux233_root {c t : ℝ} (hc : 0<c) (ht : 0<t) :
    √(t*V (c*t))=√(∫ z,(Q (c*t).toNNReal z)^2 ∂μ₀)/√(2*area M*c) := by
  have hm : 0<area M := by unfold area; have := NeZero.pos M; positivity
  rw [(flux233_eq p a hn (mul_pos hc ht)).1,show ∀ x : ℝ,t*(x/(2*area M*(c*t)))=
    x/(2*area M*c) from fun x => by field_simp]
  exact Real.sqrt_div (integral_nonneg fun _ => sq_nonneg _) _

/-- R25 §3 square-root modulus for all rescalings, including n and
1/ε². No board-dependent relaxation estimate occurs. -/
theorem flux233_modulus {c s t : ℝ} (hc : 0<c) (hs : 0<s) (ht : 0<t) :
    |√(t*V (c*t))-√(s*V (c*s))| ≤ √(|t-s|/2) := by
  have le (u v : ℝ) (hu : 0<u) (h : u<v) :
      |√(v*V (c*v))-√(u*V (c*u))| ≤ √(|v-u|/2) := by
    have hm : 0<area M := by unfold area; have := NeZero.pos M; positivity
    have k := mul_pos hc hu
    have l := mul_pos hc (hu.trans h)
    have i : (c*u).toNNReal<(c*v).toNNReal := by
      rw [← NNReal.coe_lt_coe,Real.coe_toNNReal _ k.le,Real.coe_toNNReal _ l.le]
      exact mul_lt_mul_of_pos_left h hc
    have b := root_increment233 (M:=M) p a hn (Real.toNNReal_pos.mpr k) i
    rw [Real.coe_toNNReal _ k.le,Real.coe_toNNReal _ l.le] at b
    rw [flux233_root p a hn hc (hu.trans h),flux233_root p a hn hc hu,←sub_div,abs_div,
      abs_of_pos (by positivity : 0<√(2*area M*c)),abs_of_pos (sub_pos.mpr h)]
    refine (div_le_div_of_nonneg_right b (Real.sqrt_nonneg _)).trans ?_
    rw [←Real.sqrt_div (mul_nonneg (sub_nonneg.mpr (mul_le_mul_of_nonneg_left h.le hc.le)) hm.le)]
    exact le_of_eq (congrArg Real.sqrt (by field_simp))
  rcases lt_trichotomy s t with h|rfl|h
  · exact le s t hs h
  · simp
  · rw [abs_sub_comm,abs_sub_comm t]
    exact le t s ht h

end
end SlabHeat3D
