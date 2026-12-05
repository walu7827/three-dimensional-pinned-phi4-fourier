import SlabHeat3D.ResonanceMarginals
import Mathlib.MeasureTheory.Measure.Prokhorov
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


open BoundedContinuousFunction

/-- Pass the R6 upper bound to a weak limit. Approximate a closed set
on both sides with the same continuous functions before shrinking. -/
theorem weak_wave_domination {ι : Type} {L : Filter ι} [L.NeBot]
    {μ : ι → FiniteMeasure SlabWave} {ρ : FiniteMeasure SlabWave}
    (t : Tendsto μ L (𝓝 ρ)) {σ : Measure SlabWave} [IsFiniteMeasure σ]
    (b : ∀ᶠ i in L,(μ i : Measure SlabWave)≤σ) :
    (ρ : Measure SlabWave)≤σ := by
  have c (F : Set SlabWave) (h : IsClosed F) : (ρ : Measure SlabWave) F≤σ F := by
    let d := fun n : ℕ => (1:ℝ)/(n+1)
    have p (n) : 0<d n := by unfold d; positivity
    have v (τ : Measure SlabWave) [IsFiniteMeasure τ] :=
      tendsto_lintegral_thickenedIndicator_of_isClosed τ h p
        tendsto_one_div_add_atTop_nhds_zero_nat
    refine le_of_tendsto_of_tendsto' (v (ρ : Measure SlabWave)) (v σ) (fun n => ?_)
    apply le_of_tendsto (FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.mp t
      (thickenedIndicator (p n) F))
    filter_upwards [b] with i hi
    exact lintegral_mono' hi le_rfl
  rw [Measure.le_iff]
  intro s hs
  rw [hs.measure_eq_iSup_isCompact]
  exact iSup_le fun K => iSup_le fun sub => iSup_le fun hk =>
    (c K hk.isClosed).trans (measure_mono sub)

end
end SlabHeat3D
