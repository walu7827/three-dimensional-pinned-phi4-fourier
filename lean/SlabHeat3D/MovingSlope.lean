import SlabHeat3D.ClockTesting
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory

/-- Product rule under joint continuity of evaluation. Only the fixed
input needs a time derivative, so no operator norm derivative is used. -/
theorem moving_slope {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → E →L[ℝ] ℂ) (c : Continuous (fun p : E × ℝ => F p.2 p.1))
    {Z : ℝ → E} {r : ℝ} {v : E} (z : HasDerivAt Z v r) {d : ℂ}
    (h : HasDerivAt (fun t => F t (Z r)) d r) :
    HasDerivAt (fun t => F t (Z t)) (F r v+d) r := by
  rw [hasDerivAt_iff_tendsto_slope] at h z ⊢
  have a := (c.tendsto (v,r)).comp (z.prodMk_nhds
    (show Tendsto (fun t => t) (𝓝[≠] r) (𝓝 r) from nhdsWithin_le_nhds))
  refine (a.add h).congr' (Eventually.of_forall fun t => ?_)
  change F t (slope Z r t)+slope (fun u => F u (Z r)) r t=_
  simp only [slope_def_module,map_smul,map_sub]
  module


end
end SlabHeat3D
