import SlabHeat3D.IntegratedPrefix
import SlabHeat3D.TransitPrefixes
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace SlabHeat3D
open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal Topology
noncomputable section

theorem transit_triangle_as_prefix {f : ℝ → ℝ} (hm : Measurable f) {C : ℝ} (hC : ∀ u, ‖f u‖≤C)
    {s : ℝ} (hs : 0<s) :
    (∫ r in (0:ℝ)..s,(1-r/s)*f r)=s⁻¹*(∫ r in (0:ℝ)..s,∫ u in (0:ℝ)..r,f u) := by
  rw [integrated_prefix_triangle hm hC hs.le,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro r _; field_simp

private theorem sqrt_area {s : ℝ} (hs : 0<s) :
    (∫ r in (0:ℝ)..s,Real.sqrt r)=(2/3)*s*Real.sqrt s := by
  simp_rw [Real.sqrt_eq_rpow]
  rw [integral_rpow (Or.inl (by norm_num)), Real.zero_rpow (by norm_num),
    sub_zero,Real.rpow_add hs,Real.rpow_one]
  ring

variable {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
include hν hg hε
local notation "G" => gibbs n M ν g ε

/-- The preparation contribution to the physical record, for an arbitrary
measurable Gibbs square-integrable observable. -/
theorem physical_transit_preparation_cost (hn : 0<n) {f : Phase n M → ℝ}
    (hm : Measurable f) (h2 : MemLp f 2 G) {s : ℝ≥0} (hs : 0<s) :
    |(s:ℝ)⁻¹*(∫ r in (0:ℝ)..s,transitLag ν g ε f r)|≤
      Real.sqrt (∫ x,f x^2 ∂G)/Real.sqrt (s:ℝ) := by
  have hs' : 0<(s:ℝ) := hs
  have h := physical_transit_prefix_bound hν hg hε hn hm h2 s
  rw [abs_mul,abs_of_pos (inv_pos.mpr hs')]
  apply (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hs'.le)).trans_eq
  have hsq := Real.sq_sqrt hs'.le
  have hp := Real.sqrt_pos.mpr hs'
  field_simp
  nlinarith only [hsq,congrArg (fun t : ℝ => t*Real.sqrt (∫ x,f x^2 ∂G)) hsq]

/-- The residual contribution under the record's true triangular weight.
The coefficient is obtained by integrating the family of prefix estimates. -/
theorem physical_transit_residual_cost (hn : 0<n) {f : Phase n M → ℝ}
    (hm : Measurable f) (h2 : MemLp f 2 G) {s : ℝ≥0} (hs : 0<s) :
    |∫ r in (0:ℝ)..s,(1-r/(s:ℝ))*transitLag ν g ε f r|≤
      (2/3)*Real.sqrt (s:ℝ)*Real.sqrt (∫ x,f x^2 ∂G) := by
  let k := Real.sqrt (∫ x,f x^2 ∂G)
  have hs' : 0<(s:ℝ) := hs
  obtain ⟨hm',C,hC⟩ := physical_transit_lag_control hν hg hε hn hm h2
  rw [transit_triangle_as_prefix hm' hC hs',abs_mul,abs_of_pos (inv_pos.mpr hs')]
  have h : |∫ r in (0:ℝ)..s,∫ u in (0:ℝ)..r,transitLag ν g ε f u|≤
      ∫ r in (0:ℝ)..s,Real.sqrt r*k := by
    rw [←Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le hs'.le
    · exact ae_of_all _ (fun r hr => physical_transit_prefix_bound hν hg hε hn hm h2 ⟨r,hr.1.le⟩)
    · exact (Real.continuous_sqrt.mul continuous_const).intervalIntegrable _ _
  apply (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hs'.le)).trans_eq
  rw [intervalIntegral.integral_mul_const,sqrt_area hs']
  dsimp only [k]; field_simp

end
end SlabHeat3D
