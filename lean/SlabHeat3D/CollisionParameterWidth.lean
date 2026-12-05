import SlabHeat3D.CollisionSquareWidth
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


/-- The six parameters are integrated on one fixed bounded neighbourhood.
Only the three square coordinates shrink. -/
theorem collision_parameter_width {ν : ℝ} {k : FreeWaves} (C : CollisionMorseChart ν k) :
    ∃ G : Set MorseParameter, IsOpen G ∧ 0 ∈ G ∧ volume G ≠ ∞ ∧
      ∀ {η r : ℝ},0<η → 0<r →
      (∫⁻ x in G ×ˢ Metric.ball (0:MorseVariable) r,
        ENNReal.ofReal (poissonWidth η (morseSquare C.signs x.2+C.residual x.1)))≤
        (ENNReal.ofReal (π- -π)*2*volume G)*ENNReal.ofReal r := by
  have u := (C.residual_smooth.eventually (by simp)).and
    (Metric.ball_mem_nhds (0:MorseParameter) zero_lt_one)
  obtain ⟨G,sub,op,z⟩ := mem_nhds_iff.mp u
  have c : ContinuousOn C.residual G :=
    fun x hx => (sub hx).1.continuousAt.continuousWithinAt
  have v : volume G<∞ := (measure_mono (show G ⊆ Metric.ball 0 1 from
    fun _ hx => (sub hx).2)).trans_lt measure_ball_lt_top
  refine ⟨G,op,z,v.ne,?_⟩
  intro η r h hr
  have sq : Continuous (morseSquare C.signs) := by unfold morseSquare; fun_prop
  have f : ContinuousOn (fun x : MorsePoint =>
      ENNReal.ofReal (poissonWidth η (morseSquare C.signs x.2+C.residual x.1)))
      (G ×ˢ Metric.ball 0 r) :=
    ENNReal.continuous_ofReal.comp_continuousOn ((poissonWidth_continuous h).comp_continuousOn
      ((sq.comp continuous_snd).continuousOn.add
        (c.comp continuous_fst.continuousOn (fun _ hx => hx.1))))
  rw [Measure.volume_eq_prod,setLIntegral_prod _ (f.aemeasurable
    (op.measurableSet.prod measurableSet_ball))]
  apply (lintegral_mono (fun t => collision_square_width h hr C.signs C.sign_sq (C.residual t))).trans
  rw [setLIntegral_const]
  exact le_of_eq (by ac_rfl)

end
end SlabHeat3D
