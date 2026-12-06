import SlabHeat3D.ClockMovingBand
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


/-- The two outer integrals after the change of record time. -/
def clockBand (a b α : ℝ) (f : ℝ → ℝ → ℂ) :=
  ∫ y in a..b,(middleWeight y:ℂ)*frequencyMean f (y/α)

/-- R6 §5 uses this passage first for the finite boards at fixed U,
then for the limiting short integrals as U grows. The same l occurs
in both factors inside f. -/
theorem clock_band_limit {a b : ℕ → ℝ} {A B : ℝ} (ab : A≤B)
    (order : ∀ n,a n≤b n) (ha : Tendsto a atTop (𝓝 A)) (hb : Tendsto b atTop (𝓝 B))
    (α : ℝ) {f : ℕ → ℝ → ℝ → ℂ} {g : ℝ → ℝ → ℂ}
    (m : ∀ n,Measurable (Function.uncurry (f n)))
    {D : ℝ} (d : ∀ n q l,‖f n q l‖≤D)
    (t : ∀ q l,Tendsto (fun n => f n q l) atTop (𝓝 (g q l))) :
    Tendsto (fun n => clockBand (a n) (b n) α (f n)) atTop (𝓝 (clockBand A B α g)) := by
  letI := record_probability zero_lt_one
  have v (n) : Measurable (fun y => frequencyMean (f n) (y/α)) :=
    (frequency_mean_measurable (m n)).comp (measurable_id.div measurable_const)
  have bound (n) (q) : ‖frequencyMean (f n) q‖≤D := by
    simpa [frequencyMean] using norm_integral_le_of_norm_le_const
      (μ := recordFrequency 1) (Eventually.of_forall (d n q))
  apply clock_moving_band ab order ha hb v (fun n y => bound n (y/α))
  intro y
  have meas (n) : Measurable (f n (y/α)) :=
    (m n).comp (measurable_const.prodMk measurable_id)
  exact tendsto_integral_of_dominated_convergence (μ := recordFrequency 1)
    (F := fun n => f n (y/α)) (f := g (y/α)) (fun _ => D)
    (fun n => (meas n).aestronglyMeasurable) (integrable_const _)
    (fun n => Eventually.of_forall (d n _)) (Eventually.of_forall (t _))

end
end SlabHeat3D
