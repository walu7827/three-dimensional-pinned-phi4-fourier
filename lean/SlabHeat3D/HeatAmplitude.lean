import SlabHeat3D.GradientHeatLimit
import Mathlib.Analysis.Calculus.LHopital

namespace SlabHeat3D
open Finset Matrix Filter MeasureTheory Set
open scoped Matrix Real Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false


/-- Pass from the Gaussian amplitude r to heat time r²/2. The first
derivative vanishes at zero by centering. Only its derivative at zero
is needed. -/
theorem heat_amplitude_limit {F G : ℝ → ℝ} {a : ℝ}
    (d : ∀ r ∈ Set.Ioo (-1:ℝ) 1,HasDerivAt F (G r) r)
    (z : G 0=0) (e : HasDerivAt G a 0) :
    Tendsto (fun s : ℝ => (F (Real.sqrt (2*s))-F 0)/s) (𝓝[>] 0) (𝓝 a) := by
  have u : Set.Ioo (-1:ℝ) 1 ∈ 𝓝[>] (0:ℝ) :=
    mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by norm_num) (by norm_num))
  have t : Tendsto (fun r => G r/r) (𝓝[>] (0:ℝ)) (𝓝 a) := by
    have m := e.tendsto_slope.mono_left
      (nhdsWithin_mono _ (fun r (hr : 0<r) => ne_of_gt hr))
    apply m.congr
    intro x
    rw [slope_def_field,z,sub_zero,sub_zero]
  have q (r : ℝ) : HasDerivAt (fun y : ℝ => y^2/2) r r := by
    exact (((hasDerivAt_id' r).pow 2).div_const 2).congr_deriv (by norm_num)
  have r : Tendsto (fun y => (F y-F 0)/(y^2/2)) (𝓝[>] (0:ℝ)) (𝓝 a) := by
    apply HasDerivAt.lhopital_zero_nhdsGT _ (Eventually.of_forall q) _ _ _ t
    · filter_upwards [u] with y hy using (d y hy).sub_const _
    · filter_upwards [self_mem_nhdsWithin] with y hy using ne_of_gt (show 0<y from hy)
    · simpa using (((d 0 (by norm_num)).sub_const (F 0)).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s:=Set.Ioi 0)))
    · simpa using ((q 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0)))
  have s : Tendsto (fun u : ℝ => Real.sqrt (2*u)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using ((show Continuous (fun u : ℝ => Real.sqrt (2*u)) by fun_prop).tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with y hy using
        Real.sqrt_pos.mpr (mul_pos (by norm_num) (show 0<y from hy))
  apply (r.comp s).congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  have p : 0<y := hy
  rw [Function.comp_apply,Real.sq_sqrt (by positivity)]
  ring

end
end SlabHeat3D
