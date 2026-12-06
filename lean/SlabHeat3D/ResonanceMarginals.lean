import SlabHeat3D.FixedLegWidth
import SlabHeat3D.ResonantLegCycle
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


/-- R6 before (54). One constant for every positive width, every leg,
and every measurable wave set, with the normalized Haar law. -/
theorem resonance_marginals {ν : ℝ} (p : 0<ν) :
    ∃ K : ℝ,0≤K ∧ ∀ η : ℝ,0<η → ∀ i : Fin 4,
      (resonanceMeasure ν η).map (fun k => collisionWaves k i)≤ENNReal.ofReal K • waveLaw := by
  obtain ⟨K,k,b⟩ := fixed_width_bound p
  refine ⟨K,k,fun η h i => ?_⟩
  rw [same_leg_law ν h i,Measure.le_iff]
  intro s hs
  let D := fun z => ENNReal.ofReal (poissonWidth η (collisionPhase ν z))
  have c : Measurable D := (resonance_density_cont ν h).measurable.ennreal_ofReal
  have m : MeasurableSet ((Prod.fst : FreeWaves → SlabWave) ⁻¹' s) := measurable_fst hs
  rw [Measure.map_apply measurable_fst hs,resonanceMeasure,withDensity_apply _ m,
    ←lintegral_indicator m,freeLaw,lintegral_prod _ (c.indicator m).aemeasurable,
    Measure.smul_apply,smul_eq_mul]
  have t : (∫⁻ a,s.indicator (fun _ => ENNReal.ofReal K) a ∂waveLaw)=
      ENNReal.ofReal K*waveLaw s := by rw [lintegral_indicator hs]; simp
  rw [←t]
  apply lintegral_mono
  intro a
  by_cases ha : a ∈ s
  · simp only [Set.indicator,Set.mem_preimage,ha,if_true]
    have v : Continuous (fun z => poissonWidth η (collisionPhase ν (a,z))) :=
      (resonance_density_cont ν h).comp (continuous_const.prodMk continuous_id)
    have j := v.integrable_of_hasCompactSupport (μ:=waveLaw.prod waveLaw)
      (HasCompactSupport.of_compactSpace _)
    rw [←ofReal_integral_eq_lintegral_ofReal j
      (Eventually.of_forall fun z => resonance_density_nonneg ν h (a,z))]
    exact ENNReal.ofReal_le_ofReal (b η h a)
  · simp [Set.indicator,ha]

end
end SlabHeat3D
