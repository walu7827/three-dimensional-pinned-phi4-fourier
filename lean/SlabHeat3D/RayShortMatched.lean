import SlabHeat3D.RayShortLimit
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate Matrix
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

local notation "Field₀" => ℝ → PacketPoint → ℂ
local notation "μ" => cellLaw.prod waveLaw

theorem ray_cell_interior : ∀ᵐ X ∂cellLaw,X ∈ Ioo (0:ℝ) 1 := by
  rw [cellLaw,←Measure.restrict_congr_set Ioo_ae_eq_Ico]
  exact ae_restrict_mem measurableSet_Ioo

theorem ray_cell_frame : ∀ᵐ x ∂μ,x.1 ∈ Icc (0:ℝ) 1 :=
  Measure.quasiMeasurePreserving_fst.ae (ray_cell_interior.mono fun _ h => ⟨h.1.le,h.2.le⟩)

theorem ray_wave_difference (k : SlabWave) :
    MeasurePreserving (fun q => k-q) waveLaw waveLaw := by
  have h (a : WaveCircle) : MeasurePreserving (fun q => a-q) waveHaar waveHaar := by
    unfold waveHaar
    exact Measure.measurePreserving_sub_left _ _
  exact (h k.1).prod ((h k.2.1).prod (h k.2.2))

/-- For almost every slow position the two exceptional wave sets are
null even after q ↦ k-q, for each output k. The time interval is fixed. -/
theorem ray_short_matched {L : ℝ} {a b : ℕ → Field₀} {f g : Field₀}
    (h : RayShortLimit L a f) (v : RayShortLimit L b g) :
    RayShortLimit L (fun n t => matchedSymbol (a n t) (b n t)) (fun t => matchedSymbol (f t) (g t)) := by
  obtain ⟨A,p,u⟩ := h.bound
  obtain ⟨B,bp,w⟩ := v.bound
  have bound (n t) (ht : t ∈ Icc (0:ℝ) L) (x : PacketPoint) (hx : x.1 ∈ Icc (0:ℝ) 1)
      (q : SlabWave) : ‖a n t (x.1,q)*b n t (x.1,x.2-q)‖≤A*B := by
    rw [norm_mul]
    exact mul_le_mul (u n t ht _ hx) (w n t ht _ hx) (norm_nonneg _) p
  refine ⟨fun n => bare_matched_cont (h.cont n) (v.cont n),?_,?_⟩
  · refine ⟨A*B*waveLaw.real univ,mul_nonneg (mul_nonneg p bp) measureReal_nonneg,
      fun n t ht x hx => norm_integral_le_of_norm_le_const (ae_of_all _ (bound n t ht x hx))⟩
  · have s : ∀ᵐ X ∂cellLaw,∀ᵐ q ∂waveLaw,∀ t ∈ Icc (0:ℝ) L,
        Tendsto (fun n => a n t (X,q)) atTop (𝓝 (f t (X,q))) := Measure.ae_ae_of_ae_prod h.limit
    have r := Measure.ae_ae_of_ae_prod v.limit
    filter_upwards [ray_cell_frame,Measure.quasiMeasurePreserving_fst.ae s,
      Measure.quasiMeasurePreserving_fst.ae r] with x hx i j
    intro t ht
    unfold matchedSymbol
    refine tendsto_integral_of_dominated_convergence (fun _ => A*B) (fun n => ?_)
      (integrable_const _) (fun n => ae_of_all _ (bound n t ht x hx)) ?_
    · have c : Continuous (fun q : SlabWave => a n t (x.1,q)*b n t (x.1,x.2-q)) :=
        ((h.cont n).comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).mul
          ((v.cont n).comp (continuous_const.prodMk
            (continuous_const.prodMk (continuous_const.sub continuous_id))))
      exact c.aestronglyMeasurable
    · filter_upwards [i,(ray_wave_difference x.2).quasiMeasurePreserving.ae j] with q e d
      exact (e t ht).mul (d t ht)

end
end SlabHeat3D
