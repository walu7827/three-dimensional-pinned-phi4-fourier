import SlabHeat3D.PrescribedBath
namespace SlabHeat3D
open Finset MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal Real Topology Interval ComplexConjugate InnerProductSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8192

open PacketTopology
variable {ν ℓ B : ℝ}

/-- Continuity at positive times of the measured trace follows already
from time integrability of the outgoing flux. -/
theorem bath_continuous233 {g : ℝ × SlabWave → ℂ} {T : ℝ}
    (h : Integrable (bathDensity ν g) ((volume.restrict (Ioc 0 T)).prod waveLaw)) :
    ContinuousOn (bathAverage ν g) (Ioc 0 T) := by
  let y := fun t => ∫ w,bathDensity ν g (t,w) ∂waveLaw
  have i : IntegrableOn y (Icc 0 T) :=
    (integrableOn_Icc_iff_integrableOn_Ioc (by finiteness)).mpr h.integral_prod_left
  exact ((intervalIntegral.continuousOn_primitive i).mono Ioc_subset_Icc_self).div
    Complex.continuous_ofReal.continuousOn
    (fun t ht => Complex.ofReal_ne_zero.mpr ht.1.ne')

/-- Same fixed horizon as the adjoint test of (119). The two limits in
(227) will be identified against these particular time averages. -/
theorem baths233 (p : 0<ν) (hl : 0<ℓ) (B : ℝ) :
    ContinuousOn (bathAverage ν (freeExit ν ℓ)) (Ioc 0 (ℓ*B)) ∧
    ContinuousOn (bathAverage ν (drivenExit ν ℓ (drivenSourceField p ℓ B))) (Ioc 0 (ℓ*B)) :=
  ⟨bath_continuous233 (free_bath_integrable p ℓ (ℓ*B)),
    bath_continuous233 (bath_difference p hl le_rfl (driven_source_represents p ℓ B)).1⟩

end
end SlabHeat3D
