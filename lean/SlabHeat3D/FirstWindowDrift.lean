import SlabHeat3D.ThermalDifference
import SlabHeat3D.SourceCorrelation
import Mathlib.Analysis.Calculus.ContDiff.RCLike
/-! First-order contribution of the original deterministic drift to the
short-window law of the microscopic slab. -/
namespace SlabHeat3D
open MeasureTheory ProbabilityTheory Set Filter Asymptotics
open scoped NNReal Topology
noncomputable section
variable {n M : ℕ} [NeZero M]

/-- Keep the original initial phase point and the physical additive reservoir
increment, without integrating the drift over the time window. -/
def bathOnlyState (d : ℝ) (z : PreparedSample n M) (t : ℝ) : Phase n M :=
  z.1 + (actualDrive d z t-actualDrive d z 0)

private theorem along_increment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x v : E} {f : E → ℝ} {L : E →L[ℝ] ℝ} (hf : HasStrictFDerivAt f L x)
    {Y D : ℝ → E} (hy : Tendsto Y (𝓝 (0:ℝ)) (𝓝 x)) (hd : HasDerivAt D v 0) (h0 : D 0=0) :
    Tendsto (fun t => (f (Y t+D t)-f (Y t))/t) (𝓝[≠] (0:ℝ)) (𝓝 (L v)) := by
  have hp : Tendsto (fun t => (Y t+D t,Y t)) (𝓝 (0:ℝ)) (𝓝 (x,x)) :=
    (by simpa [h0] using hy.add hd.continuousAt.tendsto : Tendsto (fun t => Y t+D t) _ _).prodMk_nhds hy
  have ho := hf.isLittleO.comp_tendsto hp
  have hb : D =O[𝓝 (0:ℝ)] (fun t => t) := by simpa only [h0,sub_zero] using hd.isBigO_sub
  have hrem : (fun t => f (Y t+D t)-f (Y t)-L (D t)) =o[𝓝 (0:ℝ)] (fun t => t) := by
    apply IsLittleO.trans_isBigO _ hb
    simpa only [Function.comp_def,add_sub_cancel_left] using ho
  have hl := (L.hasFDerivAt.comp_hasDerivAt 0 hd).tendsto_slope
  have hlin : Tendsto (fun t => L (D t)/t) (𝓝[≠] (0:ℝ)) (𝓝 (L v)) := by
    apply hl.congr
    intro t
    rw [slope_def_field]; simp [h0]
  have hr := (hrem.tendsto_div_nhds_zero.mono_left nhdsWithin_le_nhds).add hlin
  rw [zero_add] at hr
  apply hr.congr'
  filter_upwards with t
  ring

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
include hν hg hε
/-- On the original trajectories, adding back the entire deterministic drift
has the same leading effect at every bias. Only a first spatial derivative
of the test at the original initial state occurs here. -/
theorem physical_first_drift_variation (d : ℝ) (z : PreparedSample n M) {f : Phase n M → ℝ}
    (hf : ContDiff ℝ 1 f) :
    Tendsto (fun t => (f (microPath ν g ε d z t)-f (bathOnlyState d z t))/t)
      (𝓝[>] (0:ℝ)) (𝓝 (fderiv ℝ f z.1 (slabDrift ν g ε z.1))) := by
  let X := microPath ν g ε d z
  let Y := bathOnlyState d z
  let b := slabDrift (n:=n) (M:=M) ν g ε
  let D := fun t : ℝ => ∫ u in (0:ℝ)..t,b (X u)
  have hc := (smooth_slabDrift ν g ε).continuous.comp
    ((preparedState_continuous hν hg hε d z).comp continuous_real_toNNReal)
  have h0 : X 0 = z.1 := by simp only [X,microPath,Real.toNNReal_zero,preparedState_zero hν hg hε]
  have hd : HasDerivAt D (b z.1) 0 := by
    rw [←h0]
    exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable ..)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hy : Continuous Y := continuous_const.add ((actualDrive_continuous d z).sub continuous_const)
  have hy0 : Y 0=z.1 := by simp [Y,bathOnlyState]
  have he := along_increment (hf.contDiffAt.hasStrictFDerivAt (by simp) : HasStrictFDerivAt f (fderiv ℝ f z.1) z.1)
    (hy0 ▸ hy.continuousAt.tendsto : Tendsto Y (𝓝 (0:ℝ)) (𝓝 z.1)) hd (by simp [D])
  apply (he.mono_left (nhdsWithin_mono _ (fun t (ht : 0<t) => ne_of_gt ht))).congr'
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))] with t ht ht1
  have hx := (preparedState_record hν hg hε d 1 z).2 t ⟨le_of_lt ht,le_of_lt ht1⟩
  have eq : X t = Y t+D t := by change X t = z.1+_+_ at hx; rw [hx]; dsimp only [Y,bathOnlyState,D,b,X,microPath]; abel
  rw [←eq]


/-- Pointwise control of the entire deterministic drift on energy sublevels. -/
theorem slab_drift_energy_exponential :
    ∃ K : ℝ, 0≤K ∧ ∀ U : ℝ, 0≤U → ∀ x : Phase n M, Real.sqrt (energy ν g ε x)≤U →
      ‖slabDrift ν g ε x‖≤K*Real.exp (2*U) := by
  let A := ‖harmonicSlabDrift (n:=n) (M:=M) ν g‖
  let a := 6*Real.sqrt ε
  let C := max (Real.sqrt 2/ν) (Real.sqrt 2)
  let L := ‖slabDrift (n:=n) (M:=M) ν g ε 0‖
  let K := L + (A+a)*C
  have hC : 0≤C := (Real.sqrt_nonneg _).trans (le_max_right ..)
  have hK : 0≤K := by dsimp [K,L,A,a]; positivity
  refine ⟨K,hK,?_⟩
  intro U hU x hx
  have he : energy ν g ε x ≤ U^2 := (Real.sqrt_le_iff.mp hx).2
  have hp := phase_norm_of_energy_le hν hg hε he
  have hv : ‖x‖ ≤ C*U := by
    rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤2),Real.sqrt_sq hU] at hp
    rw [show C*U = max (Real.sqrt 2*U/ν) (Real.sqrt 2*U) by
      dsimp only [C]; rw [max_mul_of_nonneg _ _ hU]; congr 1; ring]
    exact hp
  have hzero : Real.sqrt (energy ν g ε (0 : Phase n M))≤U := by simpa [energy,hamiltonian,potential] using hU
  have hb := slabDrift_secant_le ν hg hε hU x 0 hx hzero
  rw [dist_zero_right,dist_eq_norm] at hb
  have hb' : ‖slabDrift ν g ε x‖ ≤ L+(A+a*U)*‖x‖ := by
    linarith [norm_sub_norm_le (slabDrift ν g ε x) (slabDrift ν g ε 0)]
  let V := Real.exp (U)
  have h1 : 1≤V := Real.one_le_exp hU
  have h2 : U ≤ V := (by linarith [Real.add_one_le_exp (U)] : U ≤ Real.exp (U))
  have hA : A≤A*V := le_mul_of_one_le_right (norm_nonneg _) h1
  have ha : 0≤a := by dsimp [a]; positivity
  have h3 : A+a*U ≤ (A+a)*V := by nlinarith only [hA,mul_le_mul_of_nonneg_left h2 ha]
  have h4 : ‖x‖ ≤ C*V := hv.trans (mul_le_mul_of_nonneg_left h2 hC)
  have h5 := mul_le_mul h3 h4 (norm_nonneg x) (by dsimp [A,a,V]; positivity)
  have hvv : 1≤V*V := one_le_mul_of_one_le_of_one_le h1 h1
  have h6 := le_mul_of_one_le_right (show 0≤L from norm_nonneg _) hvv
  change ‖slabDrift ν g ε x‖ ≤ K*Real.exp (2*U)
  rw [two_mul,Real.exp_add]; change ‖_‖ ≤ K*(V*V)
  dsimp only [K]; nlinarith only [hb',h5,h6]

/-- The original microscopic drift has a common integrable envelope on a fixed
time interval, for every pair of nonnegative face temperatures. -/
theorem physical_drift_L2_envelope (T : ℝ≥0) :
    ∃ B : PreparedSample n M → ℝ, MemLp B 2 (preparedLaw n M ν g ε) ∧ (∀ z,0≤B z) ∧
      ∀ z (d : ℝ), |d|≤2 → ∀ t ∈ Icc (0:ℝ) T, ‖slabDrift ν g ε (microPath ν g ε d z t)‖ ≤ B z := by
  obtain ⟨U,hm,hu,hi,hU⟩ := physical_sqrt_energy_exponential (n:=n) (M:=M) hν hg hε T (p:=4) (by norm_num)
  obtain ⟨K,hK,hh⟩ := slab_drift_energy_exponential (n:=n) (M:=M) hν hg hε
  have hL2 : MemLp (fun z => K*Real.exp (2*U z)) 2 (preparedLaw n M ν g ε) := by
    apply (memLp_two_iff_integrable_sq (((hm.const_mul 2).exp.const_mul K).aestronglyMeasurable)).mpr
    apply (hi.const_mul (K^2)).congr; apply ae_of_all; intro z
    change K^2*Real.exp (4*U z)=(K*Real.exp (2*U z))^2
    rw [mul_pow,←Real.exp_nat_mul]; push_cast; congr 2; ring
  refine ⟨fun z => K*Real.exp (2*U z),hL2,fun z => mul_nonneg hK (Real.exp_pos _).le,?_⟩
  intro z d hd t ht
  exact hh (U z) (hu z) _ (hU z d hd t ht)

theorem physical_drift_envelope (T : ℝ≥0) :
    ∃ B : PreparedSample n M → ℝ, Integrable B (preparedLaw n M ν g ε) ∧ (∀ z,0≤B z) ∧
      ∀ z (d : ℝ), |d|≤2 → ∀ t ∈ Icc (0:ℝ) T, ‖slabDrift ν g ε (microPath ν g ε d z t)‖ ≤ B z := by
  letI := prepared_probability (n:=n) (M:=M) hν hg hε
  obtain ⟨B,hB,h0,h⟩ := physical_drift_L2_envelope (n:=n) (M:=M) hν hg hε T
  exact ⟨B,hB.integrable (by norm_num),h0,h⟩

omit hν hg hε in
theorem bathOnlyState_measurable (d t : ℝ) : Measurable (fun z : PreparedSample n M => bathOnlyState d z t) := by
  have hm (r : ℝ) (i : BathPort M) : Measurable (fun z : PreparedSample n M => bathPath i z.2 r.toNNReal) :=
    (measurable_brownian _).comp ((measurable_pi_apply i).comp measurable_snd)
  have hw (r : ℝ) : Measurable (fun z : PreparedSample n M => actualDrive d z r) := by
    apply measurable_const.prodMk
    apply measurable_pi_lambda
    intro j
    dsimp only [actualDrive,bathKick,faceRecord]
    split_ifs <;> first
      | exact (measurable_const.mul (hm _ _)).add (measurable_const.mul (hm _ _))
      | exact (measurable_const.mul (hm _ _)).add measurable_const
      | exact measurable_const.add (measurable_const.mul (hm _ _))
      | exact measurable_const.add measurable_const
  exact measurable_fst.add ((hw t).sub (hw 0))

/-- The short-window drift correction can be averaged in the original
prepared law. Its limiting value is independent of both bath temperatures. -/
theorem physical_mean_first_drift {d : ℝ} (hd : |d|≤2) {f : Phase n M → ℝ}
    (hf : ContDiff ℝ 1 f) {K : ℝ≥0} (hK : LipschitzWith K f) :
    Tendsto (fun t => ∫ z, (f (microPath ν g ε d z t)-f (bathOnlyState d z t))/t ∂preparedLaw n M ν g ε)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ z, fderiv ℝ f z.1 (slabDrift ν g ε z.1) ∂preparedLaw n M ν g ε)) := by
  obtain ⟨B,hB,_,hb⟩ := physical_drift_envelope (n:=n) (M:=M) hν hg hε 1
  apply tendsto_integral_filter_of_dominated_convergence (fun z => (K:ℝ)*B z) _ _ (hB.const_mul _)
    (ae_of_all _ fun z => physical_first_drift_variation hν hg hε d z hf)
  · apply Eventually.of_forall
    intro t
    have hm := ((preparedState_progMeasurable hν hg hε d).stronglyAdapted.adapted t.toNNReal).mono
      ((bathFiltration n M).le _) le_rfl
    exact (((hf.continuous.measurable.comp hm).sub (hf.continuous.measurable.comp
      (bathOnlyState_measurable d t))).div_const t).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))] with t ht ht'
    apply ae_of_all
    intro z
    have ht0 : 0<t := ht
    let X := microPath ν g ε d z
    let D := ∫ u in (0:ℝ)..t,slabDrift ν g ε (X u)
    have hx := (preparedState_record hν hg hε d 1 z).2 t ⟨ht0.le,le_of_lt ht'⟩
    have he : X t-bathOnlyState d z t=D := by
      change X t = z.1+D+_ at hx
      rw [hx]; dsimp only [bathOnlyState]; abel
    have hnorm : ‖D‖≤B z*t := by
      have hb' := intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=t)
        (f:=fun u => slabDrift ν g ε (X u)) (C:=B z) (fun u hu => by
          rw [uIoc_of_le ht0.le] at hu
          exact hb z d hd u ⟨hu.1.le,hu.2.trans (le_of_lt ht')⟩)
      simpa only [sub_zero,abs_of_nonneg ht0.le] using hb'
    rw [norm_div,Real.norm_of_nonneg ht0.le,div_le_iff₀ ht0]
    have hl := hK.dist_le_mul (X t) (bathOnlyState d z t)
    rw [Real.dist_eq,dist_eq_norm,he] at hl
    exact hl.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hnorm K.coe_nonneg)



/-- On every compactly supported C¹ test, the first-order change of the true
prepared law relative to Gibbs equals that of the two pure additive kicks,
up to an error little-o of the window length. -/
theorem physical_first_window_reduction (hn : 0<n) {d : ℝ} (hd : |d|≤2)
    {f : Phase n M → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    let P := preparedLaw n M ν g ε
    Tendsto (fun t => ((∫ z, f (microPath ν g ε d z t) ∂P) - (∫ x,f x ∂gibbs n M ν g ε) -
        ((∫ z, f (bathOnlyState d z t) ∂P) - ∫ z, f (bathOnlyState 0 z t) ∂P))/t)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let P := preparedLaw n M ν g ε
  letI : IsProbabilityMeasure P := prepared_probability hν hg hε
  obtain ⟨K,hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hf (by norm_num)
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hf.continuous
  have hi {A : PreparedSample n M → Phase n M} (h : Measurable A) : Integrable (fun z => f (A z)) P :=
    (integrable_const C).mono' (hf.continuous.measurable.comp h).aestronglyMeasurable (ae_of_all _ fun z => hC (A z))
  have hm (e t : ℝ) : Measurable (fun z : PreparedSample n M => microPath ν g ε e z t) :=
    ((preparedState_progMeasurable hν hg hε e).stronglyAdapted.adapted t.toNNReal).mono
      ((bathFiltration n M).le _) le_rfl
  have he (e t : ℝ) : (∫ z, (f (microPath ν g ε e z t)-f (bathOnlyState e z t))/t ∂P) =
      ((∫ z, f (microPath ν g ε e z t) ∂P)-∫ z, f (bathOnlyState e z t) ∂P)/t := by
    rw [integral_div,integral_sub (hi (hm e t)) (hi (bathOnlyState_measurable e t))]
  have h := (physical_mean_first_drift hν hg hε hd hf hK).sub
    (physical_mean_first_drift (n:=n) (M:=M) hν hg hε (d:=0) (by norm_num) hf hK)
  rw [sub_self] at h
  apply h.congr
  intro t
  have h0 := (preparedState_equilibrium_law (M:=M) hn hν hg hε t.toNNReal).integral_comp hf.continuous.aestronglyMeasurable
  change (∫ z, f (microPath ν g ε 0 z t) ∂P) = _ at h0
  rw [he,he,h0]
  ring


end
end SlabHeat3D
