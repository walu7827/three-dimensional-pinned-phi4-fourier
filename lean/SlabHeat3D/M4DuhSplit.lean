import SlabHeat3D.M4Recursion

/-!
# M4: splitting the Duhamel solution at a time window (growing.tex, proof of le:gr-identities)

"At each outermost reading cut at `U_*=n^{1/10000}`. Beyond `U_*` the cost above ... is
negligible ...; below `U_*`, a term with `l'≥1` insertions in the current interval gains `U_*/n`."
The cut is the Duhamel splitting of `Y(r)=e^{rA}∫_0^re^{-uA}f(u)du` at `r-T`:
`Y(r)=e^{TA}Y(r-T)+∫_{r-T}^re^{(r-u)A}f(u)du` (`duh_split`): the first part is the solution
propagated over the full window, the second the sources born inside it.
-/

namespace SlabHeat3D.FiniteMin
open intervalIntegral Set

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

theorem exp_smul_add (A : V →L[ℝ] V) (s t : ℝ) :
    NormedSpace.exp ((s+t) • A)=NormedSpace.exp (s • A)*NormedSpace.exp (t • A) := by
  have c1 : Commute (s • A) (t • A) := ((Commute.refl A).smul_left s).smul_right t
  have rad := NormedSpace.expSeries_radius_eq_top ℝ (V →L[ℝ] V)
  rw [add_smul,NormedSpace.exp_add_of_commute_of_mem_ball (𝕂:=ℝ) c1
    (by rw [rad]; exact Metric.mem_eball.2 (edist_lt_top _ _))
    (by rw [rad]; exact Metric.mem_eball.2 (edist_lt_top _ _))]

/-- **Duhamel splitting at a window of length `T`.** -/
theorem duh_split (A : V →L[ℝ] V) {f : ℝ → V} (hf : Continuous f) (r T : ℝ) :
    duh A f r=NormedSpace.exp (T • A) (duh A f (r-T))+
      ∫ u in (r-T)..r,NormedSpace.exp ((r-u) • A) (f u) := by
  have cg : Continuous fun u : ℝ => NormedSpace.exp ((-u) • A) (f u) :=
    ((exp_cont A).comp continuous_neg).clm_apply hf
  unfold duh
  rw [← integral_add_adjacent_intervals (cg.intervalIntegrable 0 (r-T)) (cg.intervalIntegrable (r-T) r),
    map_add]
  congr 1
  · rw [← ContinuousLinearMap.mul_apply,← exp_smul_add,show T+(r-T)=r by ring]
  · rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ (cg.intervalIntegrable _ _)]
    refine integral_congr fun u _ => ?_
    rw [← ContinuousLinearMap.mul_apply,← exp_smul_add]; congr 3

end SlabHeat3D.FiniteMin
