import SlabHeat3D.SourceGrid
import SlabHeat3D.WindowPairing
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ}
local notation "Ω" => PreparedSample n M
local notation "μ₀" => preparedLaw n M ν g ε
local notation "G" => gibbs n M ν g ε
local notation "X" => microPath ν g ε 0
local notation "A" => equilibriumSourceAt (n:=n) (M:=M) ν g ε
variable (hν : 0<ν) (hg : 0≤g) (he : 0≤ε) (hn : 0<n)
include hν hg he hn

theorem source_envelope (T : ℝ≥0) :
    ∃ B : Ω → ℝ, MemLp B 2 μ₀ ∧ ∀ t : ℝ, t≤T → ∀ z, ‖A t z‖≤B z := by
  obtain ⟨B,m,_,h⟩ := physical_source_L2_window (M:=M) hν hg he hn T
  refine ⟨B,m,fun t ht z => ?_⟩
  have e := h z 0 (by norm_num) (t.toNNReal:ℝ≥0) ⟨by positivity,show t.toNNReal≤T from Real.toNNReal_le_iff_le_coe.mpr ht⟩
  simpa only [equilibriumSourceAt,microPath,Real.toNNReal_coe,Real.norm_eq_abs] using e

theorem source_trace_cont {f : Ω → ℝ} (hf : MemLp f 2 μ₀) :
    Continuous (fun t => ∫ z, A t z*f z ∂μ₀) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  obtain ⟨B,m,h⟩ := source_envelope (M:=M) hν hg he hn (t+1).toNNReal
  refine continuousAt_of_dominated ?_ ?_ (m.integrable_mul hf.norm) ?_
  · exact Eventually.of_forall fun s =>
      (equilibrium_source_memLp hν hg he hn s).aestronglyMeasurable.mul hf.aestronglyMeasurable
  · filter_upwards [eventually_lt_nhds (lt_add_one t)] with s hs
    exact ae_of_all _ fun z => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (h s (hs.le.trans (Real.le_coe_toNNReal _)) z) (norm_nonneg _)
  · exact ae_of_all _ fun z =>
      ((sigma_phase_continuous.comp ((preparedState_continuous hν hg he 0 z).comp
        continuous_real_toNNReal)).mul continuous_const).continuousAt

theorem source_primitive {f : Ω → ℝ} (hf : MemLp f 2 μ₀) (T : ℝ≥0) :
    (∫ z, recordS T (X z)*f z ∂μ₀)=
      ∫ t in (0:ℝ)..(T:ℝ), ∫ z, A t z*f z ∂μ₀ := by
  letI := prepared_probability (n:=n) (M:=M) hν hg he
  obtain ⟨B,m,h⟩ := source_envelope (M:=M) hν hg he hn T
  have e := window_pairing (equilibriumSourceAt_measurable hν hg he) m
    ((ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=(T:ℝ)))).mono
      (fun t ht => h t ht.2)) (integrable_const (1:ℝ)) hf
  simp only [one_mul] at e
  simp_rw [recordS,intervalIntegral.integral_of_le T.coe_nonneg]
  exact e

/-- Sharp time estimate dual to weighting the actual source. The test may
depend on the entire prepared sample, including both reservoir histories. -/
theorem source_trace_square {f : Ω → ℝ} (hf : MemLp f 2 μ₀) (T : ℝ≥0) :
    (∫ t in (0:ℝ)..(T:ℝ), (∫ z, A t z*f z ∂μ₀)^2) ≤ area M*(∫ z, f z^2 ∂μ₀) := by
  have c := source_trace_cont hν hg he hn hf
  rw [←real_l2_square hf]
  apply grid_test_square c
  intro u hu w N
  have a := source_grid_dual hν hg he hn f hf u hu w N
  dsimp only at a
  simp_rw [source_primitive hν hg he hn hf] at a
  simpa only [fun i => intervalIntegral.integral_interval_sub_left
    (c.intervalIntegrable (μ:=volume) 0 (u (i+1))) (c.intervalIntegrable 0 (u i))] using a


end
end SlabHeat3D
