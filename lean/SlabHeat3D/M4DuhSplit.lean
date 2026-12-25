import SlabHeat3D.M4Recursion
import SlabHeat3D.M4RecNorm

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

section diss
open scoped InnerProductSpace
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

/-- **The window part is small**: for a dissipative generator the sources born in the last
window of length `T` contribute at most `∫_{r-T}^r‖f‖` (`≤T·sup‖f‖`). -/
theorem window_le (B : W →L[ℝ] W) (hB : ∀ v,⟪B v,v⟫_ℝ ≤ 0) {f : ℝ → W} (hf : Continuous f) {r T : ℝ}
    (hT : 0 ≤ T) :
    ‖∫ u in (r-T)..r,NormedSpace.exp ((r-u) • B) (f u)‖ ≤ ∫ u in (r-T)..r,‖f u‖ := by
  have cf : Continuous fun u => NormedSpace.exp ((r-u) • B) (f u) :=
    ((exp_cont B).comp (continuous_const.sub continuous_id)).clm_apply hf
  have hle : r-T ≤ r := by linarith
  refine (intervalIntegral.norm_integral_le_integral_norm hle).trans ?_
  exact integral_mono_on hle (cf.norm.intervalIntegrable _ _) (hf.norm.intervalIntegrable _ _)
    fun u hu => exp_contr B hB _ (by linarith [hu.2])

/-- **Duhamel splitting with the window bound**: `Y(r)` is the full-window propagation of
`Y(r-T)` up to `∫_{r-T}^r‖f‖`. -/
theorem duh_split_le (B : W →L[ℝ] W) (hB : ∀ v,⟪B v,v⟫_ℝ ≤ 0) {f : ℝ → W} (hf : Continuous f) {r T : ℝ}
    (hT : 0 ≤ T) :
    ‖duh B f r-NormedSpace.exp (T • B) (duh B f (r-T))‖ ≤ ∫ u in (r-T)..r,‖f u‖ := by
  rw [duh_split B hf r T,add_sub_cancel_left]
  exact window_le B hB hf hT

end diss

end SlabHeat3D.FiniteMin
