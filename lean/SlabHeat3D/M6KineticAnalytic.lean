import SlabHeat3D.M6Width
import SlabHeat3D.M6Closure
import Mathlib.Analysis.Complex.CauchyIntegral

/-! # M6, R27 §4: real analyticity of the kinetic width and the continuation

For a bounded measurable reading `J` on `(0,∞)`, the Laplace moment
`α ↦ α²∫_0^∞Te^{-αT}J(T)dT` is real analytic on `α>0`: it is the restriction
of a function holomorphic on `Re z>0`. Two real analytic functions on `(0,∞)`
which agree on `(α₀,∞)` agree everywhere.
-/

namespace SlabHeat3D
open MeasureTheory Set Filter
open scoped Real Topology
noncomputable section

theorem lin_sq_exp_le {c T : ℝ} (hc : 0<c) (hT : 0 ≤ T) :
    T^2*Real.exp (-c*T) ≤ 2/c*(Real.exp (-(c/2)*T)*T) := by
  have h := m6_lin_le_exp (κ:=c/2) (T:=T) (half_pos hc)
  have e : Real.exp (-c*T)=Real.exp (-(c/2)*T)*Real.exp (-(c/2)*T) := by
    rw [← Real.exp_add]; ring_nf
  have h' : T ≤ 2/c*Real.exp (c/2*T) := by
    convert h using 2; field_simp
  have i : Real.exp (c/2*T)*Real.exp (-(c/2)*T)=1 := by rw [← Real.exp_add]; ring_nf; simp
  have pe := Real.exp_pos (-(c/2)*T)
  calc T^2*Real.exp (-c*T)=T*(T*Real.exp (-(c/2)*T))*Real.exp (-(c/2)*T) := by rw [e]; ring
    _ ≤ T*(2/c*Real.exp (c/2*T)*Real.exp (-(c/2)*T))*Real.exp (-(c/2)*T) := by
        gcongr
    _ = 2/c*(Real.exp (-(c/2)*T)*T) := by rw [mul_assoc (2/c), i]; ring

variable {J : ℝ → ℝ} {C : ℝ}

/-- The complex Laplace moment `G(z)=∫_0^∞Te^{-zT}J(T)dT`. -/
def laplaceMoment (J : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ T in Ioi (0:ℝ), (T:ℂ)*Complex.exp (-z*T)*(J T:ℂ)

theorem laplace_moment_differentiable (hJm : AEStronglyMeasurable J (volume.restrict (Ioi 0)))
    (hJb : ∀ T, 0<T → |J T| ≤ C) {z0 : ℂ} (hz : 0<z0.re) :
    DifferentiableAt ℂ (laplaceMoment J) z0 := by
  set c := z0.re/2 with hc
  have hc0 : 0<c := by positivity
  have hs : Metric.ball z0 c ∈ 𝓝 z0 := Metric.ball_mem_nhds _ hc0
  have re_ge : ∀ z ∈ Metric.ball z0 c, c ≤ z.re := by
    intro z hz'
    have := Complex.abs_re_le_norm (z-z0)
    rw [Metric.mem_ball, dist_eq_norm] at hz'
    have h2 : |(z-z0).re| < c := lt_of_le_of_lt this hz'
    rw [Complex.sub_re] at h2
    have := (abs_lt.1 h2).1
    linarith
  have Jm : AEStronglyMeasurable (fun T => (J T:ℂ)) (volume.restrict (Ioi (0:ℝ))) :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable hJm
  have meas : ∀ z : ℂ, AEStronglyMeasurable (fun T : ℝ => (T:ℂ)*Complex.exp (-z*T)*(J T:ℂ))
      (volume.restrict (Ioi (0:ℝ))) := fun z =>
    ((by fun_prop : Continuous fun T : ℝ => (T:ℂ)*Complex.exp (-z*T)).aestronglyMeasurable).mul Jm
  have expnorm : ∀ (z : ℂ) (T : ℝ), ‖Complex.exp (-z*T)‖=Real.exp (-z.re*T) := by
    intro z T; rw [Complex.norm_exp]; congr 1; simp
  let bound := fun T : ℝ => C*(2/c*(Real.exp (-(c/2)*T)*T))
  have hbound : Integrable bound (volume.restrict (Ioi (0:ℝ))) :=
    ((m6_lin_exp_integrable (half_pos hc0)).const_mul (2/c)).const_mul C
  have hC : 0 ≤ C := (abs_nonneg _).trans (hJb 1 one_pos)
  have hint : Integrable (fun T : ℝ => (T:ℂ)*Complex.exp (-z0*T)*(J T:ℂ))
      (volume.restrict (Ioi (0:ℝ))) := by
    refine ((m6_lin_exp_integrable hz).const_mul C).mono' (meas z0) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with T hT
    have hT0 : (0:ℝ)<T := hT
    rw [norm_mul, norm_mul, expnorm, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hT0]
    have := hJb T hT0
    calc T*Real.exp (-z0.re*T)*|J T| ≤ T*Real.exp (-z0.re*T)*C := by gcongr
      _ = C*(Real.exp (-z0.re*T)*T) := by ring
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜:=ℂ) (μ:=volume.restrict (Ioi (0:ℝ)))
    (F:=fun z T => (T:ℂ)*Complex.exp (-z*T)*(J T:ℂ))
    (F':=fun z T => -(T:ℂ)^2*Complex.exp (-z*T)*(J T:ℂ)) (bound:=bound) hs
    (Filter.Eventually.of_forall meas) hint
    (((by fun_prop : Continuous fun T : ℝ => -(T:ℂ)^2*Complex.exp (-z0*T)).aestronglyMeasurable).mul Jm)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with T hT z hzs
      have hT0 : (0:ℝ)<T := hT
      rw [norm_mul, norm_mul, norm_neg, norm_pow, expnorm, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hT0]
      have e1 : Real.exp (-z.re*T) ≤ Real.exp (-c*T) := by
        apply Real.exp_le_exp.2; nlinarith [re_ge z hzs]
      have l := lin_sq_exp_le hc0 hT0.le
      have := hJb T hT0
      calc T^2*Real.exp (-z.re*T)*|J T| ≤ T^2*Real.exp (-c*T)*C := by gcongr
        _ ≤ 2/c*(Real.exp (-(c/2)*T)*T)*C := by gcongr
        _ = bound T := by simp only [bound]; ring)
    hbound
    (by
      filter_upwards with T z _
      have h1 : HasDerivAt (fun z : ℂ => -z*T) (-(T:ℂ)) z := by
        simpa using ((hasDerivAt_id z).mul_const (T:ℂ)).neg
      have h2 := h1.cexp
      have h3 := (h2.const_mul (T:ℂ)).mul_const (J T:ℂ)
      convert h3 using 1; ring)
  exact key.2.differentiableAt

theorem laplace_moment_real (a : ℝ) :
    laplaceMoment J (a:ℂ)=((∫ T in Ioi (0:ℝ), T*Real.exp (-a*T)*J T:ℝ):ℂ) := by
  unfold laplaceMoment
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun T => ?_)
  simp only
  push_cast; ring_nf

/-- **The kinetic Laplace moment is real analytic on `α>0`.** -/
theorem laplace_moment_analytic (hJm : AEStronglyMeasurable J (volume.restrict (Ioi 0)))
    (hJb : ∀ T, 0<T → |J T| ≤ C) {α : ℝ} (hα : 0<α) :
    AnalyticAt ℝ (fun a : ℝ => a^2*∫ T in Ioi (0:ℝ), T*Real.exp (-a*T)*J T) α := by
  have U : IsOpen {z : ℂ | 0<z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hd : DifferentiableOn ℂ (laplaceMoment J) {z : ℂ | 0<z.re} := fun z hz =>
    (laplace_moment_differentiable hJm hJb hz).differentiableWithinAt
  have ha : AnalyticAt ℂ (laplaceMoment J) (α:ℂ) :=
    hd.analyticAt (U.mem_nhds (by simpa using hα))
  have hre : AnalyticAt ℝ (fun a : ℝ => (laplaceMoment J (a:ℂ)).re) α := ha.re_ofReal
  have e : (fun a : ℝ => (laplaceMoment J (a:ℂ)).re)=fun a => ∫ T in Ioi (0:ℝ), T*Real.exp (-a*T)*J T := by
    funext a; rw [laplace_moment_real, Complex.ofReal_re]
  rw [e] at hre
  exact (analyticAt_id.pow 2).mul hre

/-- **The kinetic width is real analytic on `α>0`**, for a bounded measurable crossing reading. -/
theorem kinetic_width_analytic {ν ℓ : ℝ} (p : 0<ν)
    (hJm : AEStronglyMeasurable (fun T => (crossingBath p ℓ T).re) (volume.restrict (Ioi 0)))
    (hJb : ∀ T, 0<T → |(crossingBath p ℓ T).re| ≤ C) {α : ℝ} (hα : 0<α) :
    AnalyticAt ℝ (kineticWidth p ℓ) α := by
  have h := laplace_moment_analytic hJm hJb hα
  have ev : (fun a : ℝ => a^2*∫ T in Ioi (0:ℝ), T*Real.exp (-a*T)*(crossingBath p ℓ T).re)
      =ᶠ[𝓝 α] kineticWidth p ℓ := by
    filter_upwards [lt_mem_nhds hα] with a ha
    unfold kineticWidth
    rw [m6_rescale (fun t => (crossingBath p ℓ t).re) ha, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun T => ?_)
    simp only; ring
  exact h.congr ev

/-- **Continuation.** Real analytic functions on `(0,∞)` which agree on `(α₀,∞)` agree on `(0,∞)`. -/
theorem analytic_continuation_pos {f g : ℝ → ℝ} (hf : ∀ α, 0<α → AnalyticAt ℝ f α)
    (hg : ∀ α, 0<α → AnalyticAt ℝ g α) {α₀ : ℝ} (h0 : 0 ≤ α₀) (heq : ∀ α, α₀<α → f α=g α) :
    ∀ α, 0<α → f α=g α := by
  have hfo : AnalyticOnNhd ℝ f (Ioi 0) := fun α h => hf α h
  have hgo : AnalyticOnNhd ℝ g (Ioi 0) := fun α h => hg α h
  have pt : (α₀+1) ∈ Ioi (0:ℝ) := by simp only [mem_Ioi]; linarith
  have ev : f =ᶠ[𝓝 (α₀+1)] g := by
    filter_upwards [lt_mem_nhds (show α₀<α₀+1 by linarith)] with a ha using heq a ha
  intro α hα
  exact hfo.eqOn_of_preconnected_of_eventuallyEq hgo isPreconnected_Ioi pt ev hα

section Physical
variable {m : ℕ → ℕ} [∀ n,NeZero (m n)]
variable {ν ℓ : ℝ} (p : 0<ν) {ε : ℕ → ℝ} (a : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
variable {D : ℝ} (hd : 0≤D) (aspect : ∀ᶠ n : ℕ in atTop,(n:ℝ)≤D*m n)
variable (hl : 0<ℓ)

include a scale hd aspect hl in
/-- The crossing reading (cross) is the limit of the physical fluxes, so it lies in
`[0,½]` and is measurable on `(0,∞)`. -/
theorem crossing_bath_bounds :
    (∀ T, 0<T → (crossingBath p ℓ T).re ∈ Icc (0:ℝ) (1/2)) ∧
      AEStronglyMeasurable (fun T => (crossingBath p ℓ T).re) (volume.restrict (Ioi 0)) := by
  let Jn := fun (n : ℕ) (t : ℝ) => physicalFlux n (m n) ν 1 (ε n) (t/ε n^2)
  have hpos : ∀ᶠ n : ℕ in atTop, 0<(n:ℝ)*ε n^2 := scale.eventually (lt_mem_nhds hl)
  have good : ∀ᶠ n : ℕ in atTop, 0<n ∧ 0<ε n := by
    filter_upwards [hpos] with n h1
    refine ⟨?_, ?_⟩
    · rcases Nat.eq_zero_or_pos n with h|h
      · subst h; simp at h1
      · exact h
    · rcases (a n).eq_or_lt with h|h
      · rw [← h] at h1; simp at h1
      · exact h
  have lim : ∀ t, 0<t → Tendsto (fun n => Jn n t) atTop (𝓝 (crossingBath p ℓ t).re) := by
    intro t ht
    have U := r25_233 p a scale hd aspect hl (u:=t/2) (v:=2*t) (half_pos ht) (by linarith)
    have hJ := U.tendsto_at (show t ∈ Icc (t/2) (2*t) from ⟨by linarith, by linarith⟩)
    have hJr := (Complex.continuous_re.tendsto _).comp hJ
    refine hJr.congr fun n => ?_
    simp only [Function.comp_apply, Complex.ofReal_re, Jn, flux233_physicalFlux]
  refine ⟨fun T hT => ?_, ?_⟩
  · have mem : ∀ᶠ n in atTop, Jn n T ∈ Icc (0:ℝ) (1/2) := by
      filter_upwards [good] with n ⟨hn, he⟩
      exact physical_flux_record (n:=n) (M:=m n) (ν:=ν) (g:=1) (ε:=ε n) p zero_le_one (a n) hn
        (div_pos hT (by positivity)) |>.2
    exact isClosed_Icc.mem_of_tendsto (lim T hT) mem
  · obtain ⟨N, hN⟩ := eventually_atTop.1 good
    refine aestronglyMeasurable_of_tendsto_ae (u:=atTop) (f:=fun n => Jn (n+N)) ?_ ?_
    · intro n
      have h := hN (n+N) (Nat.le_add_left N n)
      have hc := physical_flux_continuousOn (n:=n+N) (M:=m (n+N)) (ν:=ν) (g:=1) (ε:=ε (n+N)) p
        zero_le_one (a (n+N)) h.1
      have : ContinuousOn (Jn (n+N)) (Ioi 0) :=
        hc.comp (continuous_id.div_const _).continuousOn
          (fun t ht => show (0:ℝ)<t/ε (n+N)^2 from div_pos ht (by have := h.2; positivity))
      exact this.aestronglyMeasurable measurableSet_Ioi
    · exact ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
        (lim t ht).comp (tendsto_add_atTop_nat N)
end Physical

end
end SlabHeat3D
