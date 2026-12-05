import SlabHeat3D.WeakMarginalOrder
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


private theorem total_bound {ν η K : ℝ}
    (h : (resonanceMeasure ν η).map (fun k => collisionWaves k 0)≤ENNReal.ofReal K • waveLaw) :
    resonanceMeasure ν η Set.univ≤ENNReal.ofReal K := by
  have t := h Set.univ
  rw [Measure.map_apply (collision_leg_cont 0).measurable MeasurableSet.univ] at t
  simpa using t

/-- Finite measures for the weak topology. The density vanishes for nonpositive
widths by the definition using ofReal. Only the right limit is used. -/
def finiteResonance (ν : ℝ) (p : 0<ν) (η : ℝ) : FiniteMeasure FreeWaves :=
  ⟨resonanceMeasure ν η,⟨by
    by_cases h : 0<η
    · obtain ⟨K,_,b⟩ := resonance_marginals p
      exact (total_bound (b η h 0)).trans_lt ENNReal.ofReal_lt_top
    · have e (x) : ENNReal.ofReal (poissonWidth η x)=0 :=
        ENNReal.ofReal_eq_zero.mpr (div_nonpos_of_nonpos_of_nonneg (le_of_not_gt h)
          (by positivity))
      simp [resonanceMeasure,e]⟩⟩

/-- Every approach from positive widths has a finer nontrivial filter
along which the actual measures converge weakly. This works directly
with finite measures, without renormalizing their masses. -/
theorem resonance_weak_compact {ν : ℝ} (p : 0<ν) {L : Filter ℝ} [L.NeBot]
    (l : L≤𝓝[>] 0) :
    ∃ (F : Filter ℝ) (_ : F.NeBot),F≤L ∧
      ∃ ρ : FiniteMeasure FreeWaves,Tendsto (finiteResonance ν p) F (𝓝 ρ) := by
  obtain ⟨K,k,b⟩ := resonance_marginals p
  have c := isCompact_setOf_finiteMeasure_le_of_compactSpace FreeWaves ⟨K,k⟩
  have e : Filter.map (finiteResonance ν p) L ≤
      𝓟 {ρ : FiniteMeasure FreeWaves | ρ.mass≤⟨K,k⟩} := by
    apply le_principal_iff.mpr
    apply Filter.mem_map.mpr
    filter_upwards [l self_mem_nhdsWithin] with η h
    change (finiteResonance ν p η).mass≤⟨K,k⟩
    rw [←ENNReal.coe_le_coe,FiniteMeasure.ennreal_mass,←ENNReal.ofReal_eq_coe_nnreal k]
    exact total_bound (b η h 0)
  obtain ⟨ρ,_,t⟩ := c.exists_mapClusterPt e
  obtain ⟨F,h,u⟩ := mapClusterPt_iff_ultrafilter.mp t
  exact ⟨F,inferInstance,h,ρ,u⟩

theorem weak_resonance_marginals {ν : ℝ} (p : 0<ν) :
    ∃ K : ℝ,0≤K ∧ ∀ (L : Filter ℝ) [L.NeBot],L≤𝓝[>] 0 →
      ∀ ρ : FiniteMeasure FreeWaves,Tendsto (finiteResonance ν p) L (𝓝 ρ) →
        ∀ i : Fin 4,(ρ : Measure FreeWaves).map (fun k => collisionWaves k i)≤
          ENNReal.ofReal K • waveLaw := by
  obtain ⟨K,k,b⟩ := resonance_marginals p
  refine ⟨K,k,fun L _ l ρ t i => ?_⟩
  have v := FiniteMeasure.tendsto_map_of_tendsto_of_continuous _ _ t (collision_leg_cont i)
  letI : IsFiniteMeasure (ENNReal.ofReal K • waveLaw) := ⟨by simp⟩
  apply weak_wave_domination v
  filter_upwards [l self_mem_nhdsWithin] with η h
  exact b η h i

end
end SlabHeat3D
