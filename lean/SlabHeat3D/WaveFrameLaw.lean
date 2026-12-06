import SlabHeat3D.FixedShiftLimit
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
private theorem unit_law : MeasurePreserving unitAngle cellLaw waveHaar := by
  refine ⟨unit_angle_cont.measurable,Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply unit_angle_cont.measurable hs]
  apply (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [←integral_indicator_one (unit_angle_cont.measurable hs),←integral_indicator_one hs,
    ←cell_wave_integral]
  apply integral_congr_ae
  filter_upwards with x
  by_cases h : unitAngle x ∈ s
  · exact (Set.indicator_of_mem (show x ∈ unitAngle ⁻¹' s from h) _).trans
      (Set.indicator_of_mem h (1 : WaveCircle → ℝ)).symm
  · exact (Set.indicator_of_notMem (show x ∉ unitAngle ⁻¹' s from h) _).trans
      (Set.indicator_of_notMem h _).symm

theorem frame_point_law : MeasurePreserving framePoint frameLaw (cellLaw.prod waveLaw) := by
  let v := unit_law.prod unit_law
  exact (measurePreserving_prodAssoc cellLaw waveHaar _).comp
    ((Measure.measurePreserving_swap.prod v).comp
      (MeasurePreserving.symm _ (measurePreserving_prodAssoc waveHaar cellLaw _)))

theorem reverse_wave_law : MeasurePreserving (fun k : SlabWave => -k) waveLaw waveLaw := by
  have h : MeasurePreserving Neg.neg waveHaar waveHaar := by
    unfold waveHaar
    exact Measure.measurePreserving_neg _
  exact h.prod (h.prod h)

/-- Use the very same exceptional set as the frame mean proof, now
with X outside the Fourier norm. -/
theorem face_wave_limit {ν : ℝ} (p : 0<ν) (ℓ l q : ℝ) :
    ∀ᵐ X ∂cellLaw,∀ᵐ k ∂waveLaw,∀ i j,
      Tendsto (fun n => slabSymbol (faceFejer ν ℓ l q n) (X,k) i j)
        atTop (𝓝 (faceMatrixEntry ν ℓ l q i j (X,k))) := by
  have a : ∀ᵐ X ∂cellLaw,X ∈ Ioo (0:ℝ) 1 := by
    rw [cellLaw,←Measure.restrict_congr_set Ioo_ae_eq_Ico]
    exact ae_restrict_mem measurableSet_Ioo
  have b : ∀ᵐ x ∂cellLaw.prod waveLaw,∀ i j,ContinuousAt (faceMatrixEntry ν ℓ l q i j) x := by
    simp only [ae_all_iff]
    intro i j
    rw [←frame_point_law.map_eq,ae_map_iff frame_point_law.measurable.aemeasurable
      (measurableSet_of_continuousAt _)]
    exact face_matrix_regular p ℓ l q i j
  filter_upwards [a,Measure.ae_ae_of_ae_prod b] with X hx h
  filter_upwards [h] with k hk
  intro i j
  simp_rw [face_fejer_value p]
  exact frame_mean_limit zero_le_one (face_matrix_bound p ℓ l q i j)
    (face_entry_measurable p ℓ l q i j) hx (hk i j)

end
end SlabHeat3D
