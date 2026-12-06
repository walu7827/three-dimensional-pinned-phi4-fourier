import SlabHeat3D.FlowIncrements

namespace SlabHeat3D
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology ContDiff
noncomputable section
variable {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
include hν hg hε

/-- On each original realization the drift displacement, divided by the
window length, tends to the same initial drift at every temperature bias. -/
theorem physical_drift_displacement (e : ℝ) (z : PreparedSample n M) :
    Tendsto (fun t : ℝ => t⁻¹ • (microPath ν g ε e z t-bathOnlyState e z t))
      (𝓝[>] (0:ℝ)) (𝓝 (slabDrift ν g ε z.1)) := by
  let X := microPath ν g ε e z
  let D := fun t : ℝ => ∫ u in (0:ℝ)..t,slabDrift ν g ε (X u)
  have hc := (smooth_slabDrift ν g ε).continuous.comp
    ((preparedState_continuous hν hg hε e z).comp continuous_real_toNNReal)
  have h0 : X 0 = z.1 := by simp only [X,microPath,Real.toNNReal_zero,preparedState_zero hν hg hε]
  have hd : HasDerivAt D (slabDrift ν g ε z.1) 0 := by
    rw [←h0]
    exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable ..)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  apply (hd.tendsto_slope.mono_left (nhdsWithin_mono _ (fun t (ht : 0<t) => ne_of_gt ht))).congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))] with t ht ht1
  have hx := (preparedState_record hν hg hε e 1 z).2 t ⟨le_of_lt ht,le_of_lt ht1⟩
  have he : X t-bathOnlyState e z t=D t := by
    change X t=z.1+D t+_ at hx
    rw [hx]; dsimp only [bathOnlyState]; abel
  change slope D 0 t=t⁻¹ • (X t-bathOnlyState e z t)
  simp [slope_def_module,he,D]

private theorem window_endpoints (e : ℝ) (z : PreparedSample n M) :
    Tendsto (microPath ν g ε e z) (𝓝[>] (0:ℝ)) (𝓝 z.1) ∧
    Tendsto (bathOnlyState e z) (𝓝[>] (0:ℝ)) (𝓝 z.1) := by
  have h1 := ((preparedState_continuous hν hg hε e z).comp continuous_real_toNNReal).continuousAt (x:=(0:ℝ))
  have h2 : Continuous (bathOnlyState e z) := continuous_const.add ((actualDrive_continuous e z).sub continuous_const)
  constructor
  · simpa only [Function.comp_def,Real.toNNReal_zero,preparedState_zero hν hg hε,microPath] using h1.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  · simpa [bathOnlyState] using (h2.continuousAt (x:=(0:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))

/-- Realized short-window drift cancellation for smooth terminal observables. -/
theorem realized_test_drift_cancellation (f : Phase n M → ℝ) (hf : ContDiff ℝ ∞ f) (z : PreparedSample n M) (w : BathSample M)
    (u : ℝ≥0) {d : ℝ} (hd : |d|≤2) :
    let F := fun x : Phase n M => f (microPath ν g ε d (x,w) u)
    let D := fun e t => F (microPath ν g ε e z t)-F (bathOnlyState e z t)
    Tendsto (fun t => (D d t-D 0 t)/t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let X := fun e => microPath ν g ε e z
  let Y := fun e => bathOnlyState e z
  let S := fun e (t:ℝ) => t⁻¹ • (X e t-Y e t)
  let b := slabDrift ν g ε z.1
  let F := fun x : Phase n M => f (microPath ν g ε d (x,w) u)
  have hs (e) : Tendsto (S e) (𝓝[>] (0:ℝ)) (𝓝 b) := physical_drift_displacement hν hg hε e z
  have he (e) := window_endpoints hν hg hε e z
  let R := ‖z.1‖+1
  have br {f : ℝ → Phase n M} (hf : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 z.1)) : ∀ᶠ t in 𝓝[>] (0:ℝ), ‖f t‖≤R :=
    (hf.norm.eventually_le_const (by dsimp [R]; linarith))
  obtain ⟨C,hC,h⟩ := microscopic_test_four_points hν hg hε f hf u w d hd R
  have hS : Tendsto (fun t => ‖S d t-S 0 t‖) (𝓝[>] (0:ℝ)) (𝓝 0) := by simpa using ((hs d).sub (hs 0)).norm
  have hY : Tendsto (fun t => ‖Y d t-Y 0 t‖) (𝓝[>] (0:ℝ)) (𝓝 0) := by simpa using ((he d).2.sub (he 0).2).norm
  have hlim : Tendsto (fun t => C*(‖S d t-S 0 t‖+‖Y d t-Y 0 t‖*‖S 0 t‖)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (hS.add (hY.mul (hs 0).norm)).const_mul C
  apply squeeze_zero_norm' _ hlim
  filter_upwards [self_mem_nhdsWithin,br (he d).1,br (he d).2,br (he 0).1,br (he 0).2] with t ht hx hy hz hw
  have ht0 : 0<t := ht
  have hv := h _ _ _ _ hx hy hz hw u ⟨u.coe_nonneg,le_rfl⟩
  change |((F (X d t)-F (Y d t))-(F (X 0 t)-F (Y 0 t)))/t|≤_
  rw [abs_div,abs_of_pos ht0,div_eq_inv_mul]
  apply (mul_le_mul_of_nonneg_left hv (inv_nonneg.mpr ht0.le)).trans_eq
  dsimp only [S]; rw [←smul_sub,norm_smul,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos ht0]
  ring

/-- For the true heat source evolved through a fixed future bath path, the
two short-window drift corrections cancel to first order on every sample. -/
theorem realized_source_drift_cancellation (z : PreparedSample n M) (w : BathSample M)
    (u : ℝ≥0) {d : ℝ} (hd : |d|≤2) :
    let F := fun x : Phase n M => sigma (microPath ν g ε d (x,w) u).2
    let D := fun e t => F (microPath ν g ε e z t)-F (bathOnlyState e z t)
    Tendsto (fun t => (D d t-D 0 t)/t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  exact realized_test_drift_cancellation hν hg hε (fun x => sigma x.2) (by unfold sigma; fun_prop) z w u hd

end
end SlabHeat3D
