import SlabHeat3D.WeakResonance
import SlabHeat3D.DispersionDetOrigin
import SlabHeat3D.DispersionDetMeasurable
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


theorem haar_regular_dispersion {ν : ℝ} (p : 0<ν) :
    ∀ᵐ k ∂waveLaw,(dispersionHessian ν k).det≠0 :=
  analytic_wave_nonzero (dispersion_det_measurable p) (angular_det_analytic p)
    (by rw [dispersion_det_origin p]; positivity)

/-- R6 before (54). No weak limit charges a configuration with even
one singular dispersion Hessian. The collision phase may still be critical. -/
theorem weak_regular_legs {ν : ℝ} (p : 0<ν) {L : Filter ℝ} [L.NeBot]
    (l : L≤𝓝[>] 0) {ρ : FiniteMeasure FreeWaves}
    (t : Tendsto (finiteResonance ν p) L (𝓝 ρ)) :
    ∀ᵐ k ∂(ρ : Measure FreeWaves),∀ i : Fin 4,(dispersionHessian ν (collisionWaves k i)).det≠0 := by
  obtain ⟨K,_,b⟩ := weak_resonance_marginals p
  rw [ae_all_iff]
  intro i
  have h : (ρ : Measure FreeWaves).map (fun k => collisionWaves k i) ≪ waveLaw :=
    (Measure.absolutelyContinuous_of_le (b L l ρ t i)).trans Measure.smul_absolutelyContinuous
  exact ae_of_ae_map (collision_leg_cont i).measurable.aemeasurable
    ((haar_regular_dispersion p).filter_mono h.ae_le)

end
end SlabHeat3D
