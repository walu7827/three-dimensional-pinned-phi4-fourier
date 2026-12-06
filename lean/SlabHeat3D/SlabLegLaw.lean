import SlabHeat3D.SlabRayMeas
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

private theorem span_law (w : Bool) : MeasurePreserving (firstSpan w) volume volume := by
  cases w
  · exact MeasurePreserving.id _
  · exact Measure.measurePreserving_sub_left volume (1:ℝ)

private theorem leg_position_law (d a : ℝ) (s : Bool) (k : ℝ) (j : ℕ) :
    MeasurePreserving (fun X => rayPosition d X a s k j) volume volume :=
  (span_law (imageWall (firstWall s k) j)).comp
    ((measurePreserving_sub_right volume (normalTravel d k*a)).comp
      ((measurePreserving_add_right volume (j:ℝ)).comp (span_law (firstWall s k))))

private theorem leg_wave_law (j : ℕ) :
    MeasurePreserving (fun w : WaveCircle => (((-1:ℝ)^j*normalAngle w:ℝ):WaveCircle))
      waveHaar waveHaar := by
  rcases neg_one_pow_eq_or ℝ j with e|e
  · simp only [e,one_mul,normal_angle_coe]
    exact MeasurePreserving.id _
  · simp only [e,neg_one_mul,AddCircle.coe_neg,normal_angle_coe]
    unfold waveHaar
    exact Measure.measurePreserving_neg _

/-- Before cutting to the actual j-hit region, each leg preserves the
ambient product measure. The offset depends on k and the transverse waves. -/
theorem ray_leg_law (ν : ℝ) (s : Bool) (a : ℝ) (j : ℕ) :
    MeasurePreserving (rayLegMap ν s a j) (volume.prod waveLaw) (volume.prod waveLaw) := by
  let g := fun k : SlabWave => fun X => (rayLegMap ν s a j (X,k)).1
  have m : Measurable (Function.uncurry g) :=
    (ray_leg_meas ν s (a:=fun _ => a) j measurable_const measurable_swap).fst
  have e (k : SlabWave) : Measure.map (g k) volume=volume :=
    (leg_position_law (limitingNormalMass ν k.2.1 k.2.2) a s (normalAngle k.1) j).map_eq
  have v := (leg_wave_law j).prod (MeasurePreserving.id (waveHaar.prod waveHaar))
  exact Measure.measurePreserving_swap.comp
    ((v.skew_product m (ae_of_all _ e)).comp Measure.measurePreserving_swap)

end
end SlabHeat3D
