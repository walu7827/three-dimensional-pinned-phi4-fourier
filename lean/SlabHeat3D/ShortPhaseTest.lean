import SlabHeat3D.LongDensityDual
namespace SlabHeat3D
open Finset MeasureTheory Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Topology NNReal ComplexConjugate
open Filter
variable {T u : ℝ}
local notation "μ₀" => volume.restrict (Icc (0:ℝ) T)

def cancellingPhase (z : ℂ) := conj z/‖z‖

theorem cancelling_phase_unit (z : ℂ) : ‖cancellingPhase z‖≤1 := by
  by_cases h : z=0
  · simp [h,cancellingPhase]
  simp [cancellingPhase,norm_ne_zero_iff.mpr h]

theorem cancelling_phase_mul (z : ℂ) : cancellingPhase z*z=(‖z‖:ℂ) := by
  by_cases h : z=0
  · simp [h]
  have p : (‖z‖:ℂ)≠0 := by exact_mod_cast norm_ne_zero_iff.mpr h
  rw [cancellingPhase,div_mul_eq_mul_div,mul_comm (conj z),Complex.mul_conj,
    Complex.normSq_eq_norm_sq,Complex.ofReal_pow,sq,mul_div_cancel_right₀ _ p]

/-- Choose the phase only after the frequency integral in (181). -/
theorem short_phase_test (hu : 0≤u) (le : u≤T) {j : ℝ → ℂ} (cj : Continuous j) :
    ∃ w : ℝ → ℂ,MemLp w 2 μ₀ ∧ (∀ᵐ t ∂μ₀,‖w t‖≤1) ∧
      timeSize T w≤Real.sqrt u ∧
      (∫ t in Icc 0 u,‖j t‖)=‖∫ t,w t*j t ∂μ₀‖ := by
  let v := fun t => cancellingPhase (j t)
  let w := (Icc 0 u).indicator v
  have mv : Measurable v := by unfold v cancellingPhase; fun_prop
  have unit (t) : ‖w t‖≤1 := by
    by_cases h : t ∈ Icc 0 u
    · simpa only [w,indicator_of_mem h] using cancelling_phase_unit (j t)
    · simp [w,h]
  have sub : Icc 0 u ⊆ Icc 0 T := Icc_subset_Icc_right le
  refine ⟨w,MemLp.of_bound (mv.indicator measurableSet_Icc).aestronglyMeasurable 1
    (ae_of_all _ unit),ae_of_all _ unit,?_,?_⟩
  · rw [localized_size measurableSet_Icc sub v]
    apply Real.sqrt_le_sqrt
    have m : MemLp v 2 (volume.restrict (Icc (0:ℝ) u)) :=
      MemLp.of_bound mv.aestronglyMeasurable 1 (ae_of_all _ fun t => cancelling_phase_unit (j t))
    apply (integral_mono ((memLp_two_iff_integrable_sq_norm m.aestronglyMeasurable).mp m)
      (integrable_const (1:ℝ)) (fun t => by
        simpa using pow_le_pow_left₀ (norm_nonneg _) (cancelling_phase_unit (j t)) 2)).trans
    simp [Measure.real,Real.volume_Icc,hu]
  · rw [density_localize measurableSet_Icc sub v (fun t z => z*j t) (by simp)]
    simp only [v,cancelling_phase_mul,integral_complex_ofReal,Complex.norm_real,Real.norm_eq_abs]
    exact (abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)).symm

end
end SlabHeat3D
