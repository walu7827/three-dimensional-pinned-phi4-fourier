import SlabHeat3D.ContourMeasurability
namespace SlabHeat3D
open Complex Finset MeasureTheory
open scoped ENNReal BigOperators
noncomputable section

def siteContourError {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
    {n M : ℕ} [NeZero M] (i j : Site n M) (J : ℕ) (x t y : ℝ) :=
  let z := verticalPoint x y
  faceModeAverage (i.2-j.2) (fun k => Complex.exp (z*t)*modeTruncationError hν hε hs n M k j.1 i.1 z J/z)

theorem measurable_site_contour_error {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
    {n M : ℕ} [NeZero M] (i j : Site n M) (J : ℕ) {x : ℝ} (hx : x≠0) (t : ℝ) :
    Measurable (siteContourError hν hε hs i j J x t) := by
  have z := (continuous_vertical_point x).measurable
  unfold siteContourError faceModeAverage
  refine Measurable.div ?_ measurable_const
  apply Finset.measurable_fun_sum; intro k _
  exact measurable_const.mul (((Complex.continuous_exp.measurable.comp (z.mul measurable_const)).mul
    (measurable_mode_truncation hν hε hs hx k j.1 i.1 J)).div z)

/-- Ordinary absolute integrability and integral inequality for the actual
Fourier-synthesized truncation error on each contour, with a fixed J(B). -/
theorem physical_site_absolute_contour_integral {ν B : ℝ} (hν : 0<ν) (hb : 0≤B) :
    ∃ η E K : ℝ,0<η ∧ 0<E ∧ 3*E<ν^4 ∧ 0<K ∧ ∃ J N : ℕ,0<J ∧
    ∀ (n M : ℕ) [NeZero M],N≤n → ∀ (ε : ℝ) (hε : 0≤ε) (_ : ε≤E) (hs : 3*ε<ν^4)
    (i j : Site n M) (t : ℝ),0≤t → t≤B*n →
    ‖faceModeAverage (i.2-j.2) (fun k => modeTruncationError hν hε hs n M k j.1 i.1 0 J)‖≤K*Real.exp (-(n:ℝ)) ∧
    ∀ x : ℝ,|x|=η → let f := siteContourError hν hε hs i j J x t
      Integrable f ∧ (∫ y : ℝ,‖f y‖)≤K*Real.exp (-(n:ℝ))*Real.pi := by
  obtain ⟨η,E,K,ep,Ep,sm,kp,J,N,jp,bound⟩ := physical_site_contour_truncation hν hb
  refine ⟨η,E,K,ep,Ep,sm,kp,J,N,jp,?_⟩
  intro n M inst hn ε hε he hs i j t ht htime
  obtain ⟨st,dy⟩ := bound n M hn ε hε he hs i j t ht htime
  refine ⟨st,?_⟩; intro x hx f
  have xn : x≠0 := fun h => by rw [h,abs_zero] at hx; linarith only [hx,ep]
  have m : Measurable f := measurable_site_contour_error hν hε hs i j J xn t
  have b : (∫⁻ y : ℝ,ENNReal.ofReal ‖f y‖)≤ENNReal.ofReal (K*Real.exp (-(n:ℝ))*Real.pi) := dy x hx
  have fi : Integrable f := ⟨m.aestronglyMeasurable,(hasFiniteIntegral_iff_norm _).mpr (b.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨fi,?_⟩
  rw [←ofReal_integral_eq_lintegral_ofReal fi.norm (Filter.Eventually.of_forall (fun y => norm_nonneg (f y)))] at b
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp b

end
end SlabHeat3D
