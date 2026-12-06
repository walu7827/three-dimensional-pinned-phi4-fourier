import SlabHeat3D.Loss208Density
import SlabHeat3D.Loss208Diagonal
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped Real NNReal ENNReal ComplexConjugate
variable {ν : ℝ} (p : 0<ν)
local notation "ρ" => (regularResonance ν p : Measure FreeWaves)

include p in
/-- R23 (208) as a measure identity on the outer torus. The right
side projects the weighted regular coarea law of R6. -/
theorem marginal_measure208 :
    waveLaw.withDensity (fun k => ENNReal.ofReal (loss208 ν k))=
      ((ρ).withDensity (fun k => ENNReal.ofReal (density208 ν k))).map Prod.fst := by
  have a := loss_cont208 p
  have b := density_cont208 p
  haveI : IsFiniteMeasure (waveLaw.withDensity (fun k => ENNReal.ofReal (loss208 ν k))) :=
    isFiniteMeasure_withDensity_ofReal
      (a.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).hasFiniteIntegral
  haveI : IsFiniteMeasure ((ρ).withDensity (fun k => ENNReal.ofReal (density208 ν k))) :=
    isFiniteMeasure_withDensity_ofReal
      (b.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).hasFiniteIntegral
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro g
  rw [integral_map measurable_fst.aemeasurable g.continuous.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul a.measurable.ennreal_ofReal
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)),
    integral_withDensity_eq_integral_toReal_smul b.measurable.ennreal_ofReal
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simpa only [ENNReal.toReal_ofReal (loss_nonneg208 p _),
    ENNReal.toReal_ofReal (density_pos208 p _).le,smul_eq_mul] using real_test208 p g.continuous

end
end SlabHeat3D.EulerSum
