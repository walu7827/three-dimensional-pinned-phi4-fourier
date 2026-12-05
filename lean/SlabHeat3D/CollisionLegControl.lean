import SlabHeat3D.RegularResonance
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


def collisionSeam : Set SlabWave := {w | (fourier 1 w.1).im=0}

theorem collision_seam_closed : IsClosed collisionSeam :=
  isClosed_eq (Complex.continuous_im.comp ((fourier 1).continuous.comp continuous_fst))
    continuous_const

/-- A common finite single-leg majorant controls the positive widths
and the regular surface, and gives zero mass to the grazing angles. -/
theorem collision_leg_control {ν : ℝ} (p : 0<ν) :
    ∃ σ : Measure SlabWave,IsFiniteMeasure σ ∧ σ collisionSeam=0 ∧
      (∀ η : ℝ,0<η → ∀ i : Fin 4,
        (resonanceMeasure ν η).map (fun k => collisionWaves k i)≤σ) ∧
      (∀ i : Fin 4,((regularResonance ν p : Measure FreeWaves).map
        (fun k => collisionWaves k i))≤σ) := by
  obtain ⟨K,_,b⟩ := resonance_marginals p
  let σ := ENNReal.ofReal K • waveLaw
  letI : IsFiniteMeasure σ := ⟨by simp [σ]⟩
  refine ⟨σ,inferInstance,?_,b,?_⟩
  · have v : ∀ᵐ w ∂waveLaw,(fourier 1 w.1).im≠0 :=
      Measure.quasiMeasurePreserving_fst.ae normal_wave_regular
    have z : waveLaw collisionSeam=0 := by simpa [ae_iff,collisionSeam] using v
    simp [σ,z]
  · intro i
    have t := FiniteMeasure.tendsto_map_of_tendsto_of_continuous _ _
      (tendsto_regular_resonance p) (collision_leg_cont i)
    apply weak_wave_domination t
    filter_upwards [self_mem_nhdsWithin] with η h
    exact b η h i

theorem collision_leg_union_bound {μ : Measure FreeWaves} [IsFiniteMeasure μ]
    {σ : Measure SlabWave} [IsFiniteMeasure σ]
    (b : ∀ i : Fin 4,μ.map (fun k => collisionWaves k i)≤σ)
    {U : Set SlabWave} (o : IsOpen U) :
    μ.real (⋃ i : Fin 4,(fun k => collisionWaves k i) ⁻¹' U)≤4*σ.real U := by
  apply (measureReal_iUnion_fintype_le _).trans
  have a (i : Fin 4) : μ.real ((fun k => collisionWaves k i) ⁻¹' U)≤σ.real U := by
    have t := b i U
    rw [Measure.map_apply (collision_leg_cont i).measurable o.measurableSet] at t
    exact ENNReal.toReal_mono (measure_ne_top σ U) t
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => a i)

theorem collision_leg_mass_bound {μ : Measure FreeWaves} {σ : Measure SlabWave}
    [IsFiniteMeasure σ] (b : ∀ i : Fin 4,μ.map (fun k => collisionWaves k i)≤σ) :
    μ.real Set.univ≤σ.real Set.univ := by
  have t := b 0 Set.univ
  rw [Measure.map_apply (collision_leg_cont 0).measurable MeasurableSet.univ,
    Set.preimage_univ] at t
  exact ENNReal.toReal_mono (measure_ne_top _ _) t

end
end SlabHeat3D
