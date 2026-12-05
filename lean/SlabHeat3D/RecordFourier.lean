import SlabHeat3D.TentInversion
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
open scoped FourierTransform Interval
open Real (sinc)

/-- R3 (17). Convert the cycles in Fourier inversion to the angular
frequency of the paper. The Jacobian is t/(2π). -/
theorem record_fourier {t : ℝ} (ht : 0<t) (s : ℝ) :
    (∫ x,portPhase x s ∂recordFrequency t)=(recordTent t s:ℂ) := by
  let a := 2*π/t
  let g := fun x => recordDensity t x • portPhase x s
  have p : 0<a := by unfold a; positivity
  have d : a⁻¹=t/(2*π) := inv_div _ _
  have h (w : ℝ) : g (a*w)=a⁻¹ • (portPhase (2*π*w) (s/t)*(sinc (2*π*w/2):ℂ)^2) := by
    have b : t*(a*w)=2*π*w := by unfold a; field_simp
    have c : a*w*s=2*π*w*(s/t) := by unfold a; ring
    dsimp only [g,recordDensity,portPhase]
    rw [b,c,d,Complex.real_smul,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_pow]
    ring
  have k := Measure.integral_comp_mul_left g a
  simp_rw [h] at k
  rw [integral_smul,tent_inversion,abs_of_pos (inv_pos.mpr p)] at k
  have e : unitTent (s/t)=(recordTent t s:ℂ) := by
    simp [unitTent,recordTent,abs_div,abs_of_pos ht]
  rw [record_frequency_integral ht,←e]
  exact (smul_right_injective ℂ (inv_ne_zero p.ne') k).symm

theorem record_probability {t : ℝ} (ht : 0<t) : IsProbabilityMeasure (recordFrequency t) := by
  have a := record_fourier ht 0
  rw [record_frequency_integral ht] at a
  have e : (∫ x,recordDensity t x)=1 := by
    apply Complex.ofReal_injective
    simpa only [portPhase,mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,
      Complex.real_smul,mul_one,integral_complex_ofReal,recordTent,abs_zero,zero_div,sub_zero,
      max_eq_right zero_le_one] using a
  constructor
  rw [recordFrequency,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ←ofReal_integral_eq_lintegral_ofReal (record_density_integrable ht)
      (Eventually.of_forall (record_density_nonneg ht.le)),e,ENNReal.ofReal_one]

/-- The variable used jointly by both records of R5 (40). -/
theorem record_fourier_unit {t : ℝ} (ht : 0<t) (s : ℝ) :
    (∫ l,portPhase (l/t) s ∂recordFrequency 1)=(recordTent t s:ℂ) := by
  have e (l : ℝ) : portPhase (l/t) s=portPhase l (s/t) := by
    unfold portPhase
    rw [show l/t*s=l*(s/t) by ring]
  simp_rw [e,record_fourier zero_lt_one]
  simp [recordTent,abs_div,abs_of_pos ht]

end
end SlabHeat3D
