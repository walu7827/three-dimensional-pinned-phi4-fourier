import SlabHeat3D.DelayedLoss
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open Set Filter

theorem half_line_pair {f g : ℝ → ℝ} {z : ℝ → ℂ} (cf : Continuous f) (cg : Continuous g)
    (p : ∀ t, 0≤f t) (q : ∀ t, 0≤g t)
    (i : IntegrableOn (fun t => f t^2) (Ioi 0)) (j : IntegrableOn (fun t => g t^2) (Ioi 0))
    (c : Continuous z) (bound : ∀ t, ‖z t‖≤f t*g t) :
    IntegrableOn z (Ioi 0) ∧
      (∫ t in Ioi (0:ℝ), ‖z t‖)≤
        Real.sqrt (∫ t in Ioi (0:ℝ), f t^2)*Real.sqrt (∫ t in Ioi (0:ℝ), g t^2) := by
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  have a : MemLp f 2 μ := (memLp_two_iff_integrable_sq cf.aestronglyMeasurable).mpr i
  have b : MemLp g 2 μ := (memLp_two_iff_integrable_sq cg.aestronglyMeasurable).mpr j
  have k : Integrable (fun t => f t*g t) μ := a.integrable_mul b
  have v : Integrable z μ := k.mono' c.aestronglyMeasurable (Eventually.of_forall bound)
  refine ⟨v,(integral_mono v.norm k bound).trans ?_⟩
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (f := f) (g := g) (Eventually.of_forall p) (Eventually.of_forall q)
    (by simpa using a) (by simpa using b)
  simpa only [Real.sqrt_eq_rpow,Real.rpow_two] using h

end
end SlabHeat3D
