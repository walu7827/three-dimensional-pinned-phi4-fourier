import SlabHeat3D.Pos208Chart
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped Real NNReal ENNReal ComplexConjugate

open private waveSection SectionAt from SlabHeat3D.CollisionAngleSection

/-- In a small outer neighborhood the centered angular section lies
in the chosen ball. Its Haar pushforward is bounded by angular volume,
including the normalization by (2π)³ already proved in R6. -/
theorem outer_ball208 (a : SlabWave) {r : ℝ} (hr : 0<r) :
    ∃ U : Set SlabWave,IsOpen U ∧ a ∈ U ∧ ∀ g : SlabWave → ℝ≥0∞,
      Measurable g → Function.support g ⊆ U →
      (∫⁻ x,g x ∂waveLaw)≤∫⁻ y : RealTriple,(Metric.ball 0 r).indicator
        (fun z => g (a+torusAngles z)) y := by
  obtain ⟨R,mR,zR,vR,cR,dR⟩ := waveSection a
  have h := cR.self_of_nhds.preimage_mem_nhds
    (show Metric.ball 0 r ∈ 𝓝 (R a) by rw [zR]; exact Metric.ball_mem_nhds _ hr)
  obtain ⟨U,b,o,m⟩ := mem_nhds_iff.mp h
  refine ⟨U,o,m,fun g c t => ?_⟩
  let F := (Metric.ball (0:RealTriple) r).indicator (fun z => g (a+torusAngles z))
  have v : Measurable F := (c.comp (show Continuous (fun z => a+torusAngles z) by
    unfold torusAngles; fun_prop).measurable).indicator measurableSet_ball
  refine le_trans ?_ (lintegral_mono' dR (le_refl F))
  rw [lintegral_map v mR]
  apply lintegral_mono
  intro x
  by_cases z : g x=0
  · rw [z]; exact bot_le
  · unfold F
    simp only [Set.indicator_of_mem (show R x ∈ Metric.ball 0 r from b (t z)),vR,le_refl]

end
end SlabHeat3D.EulerSum
