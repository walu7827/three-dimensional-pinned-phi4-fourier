import SlabHeat3D.BathMaximum
import Mathlib.MeasureTheory.Integral.Layercake

namespace SlabHeat3D
open Set MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section
variable {n M : ℕ} [NeZero M]

private theorem gaussian_exp_square {h : ℝ≥0} (hh : 0<h) {b : ℝ} (hb : b<1/(2*(h:ℝ))) :
    Integrable (fun x : ℝ => Real.exp (b*x^2)) (gaussianReal 0 h) := by
  rw [gaussianReal_of_var_ne_zero 0 hh.ne',integrable_withDensity_iff_integrable_smul'
    (measurable_gaussianPDF 0 h) (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  have hi := (integrable_exp_neg_mul_sq (sub_pos.mpr hb)).const_mul (Real.sqrt (2*Real.pi*(h:ℝ)))⁻¹
  apply hi.congr
  filter_upwards with x
  change _ = (ENNReal.ofReal (gaussianPDFReal 0 h x)).toReal * Real.exp (b*x^2)
  rw [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 h x)]
  simp only [gaussianPDFReal,sub_zero,mul_assoc,←Real.exp_add]
  congr 2
  ring

/-- A continuous record on every cell has a Gaussian-scale exponential square
moment. Neither independence between cells nor an a priori Brownian maximum
estimate is assumed. The number of cells and ports affects the integral,
but it does not reduce the allowed exponent. -/
theorem meshNoise_exp_square_integrable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε)
    {h : ℝ≥0} (hh : 0<h) (N : ℕ) {b : ℝ} (hb0 : 0<b) (hb : b<1/(2*(h:ℝ))) :
    Integrable (fun z : PreparedSample n M => Real.exp (b*‖meshNoise h N z‖^2)) (preparedLaw n M ν g ε) := by
  let P := preparedLaw n M ν g ε
  let G := gaussianReal 0 h
  let X := fun z : PreparedSample n M => Real.exp (b*‖meshNoise h N z‖^2)
  let Y := fun x : ℝ => Real.exp (b*x^2)
  let K : ℝ≥0∞ := 1+4*(Fintype.card (Fin N × BathPort M):ℝ≥0∞)
  letI := prepared_probability (n:=n) (M:=M) hν hg hε
  have hX : Measurable X := (measurable_const.mul ((meshNoise_measurable (n:=n) (M:=M) h N).norm.pow_const 2)).exp
  have hY : Measurable Y := (measurable_const.mul (measurable_id.pow_const 2)).exp
  have hi := gaussian_exp_square hh hb
  have hx : 0≤ᵐ[P] X := ae_of_all _ (fun _ => (Real.exp_pos _).le)
  have hy : 0≤ᵐ[G] Y := ae_of_all _ (fun _ => (Real.exp_pos _).le)
  have hK : K ≠ ∞ := by dsimp [K]; finiteness
  have tail (t : ℝ) : P {z | t<X z} ≤ K*G {x | t<Y x} := by
    by_cases ht : 1≤t
    · let r := Real.sqrt (Real.log t/b)
      have hlog : 0≤Real.log t/b := div_nonneg (Real.log_nonneg ht) hb0.le
      have eq (u : ℝ) (hu : 0≤u) : t<Real.exp (b*u^2) ↔ r<u := by
        rw [←Real.log_lt_log_iff (by linarith : 0<t) (Real.exp_pos _),Real.log_exp,
          show r<u ↔ Real.log t/b<u^2 from Real.sqrt_lt hlog hu,div_lt_iff₀ hb0,mul_comm b]
      have eqX : {z | t<X z}={z : PreparedSample n M | r<‖meshNoise h N z‖} :=
        Set.ext (fun z => eq _ (norm_nonneg _))
      have eqY : {x | t<Y x}={x : ℝ | r<abs x} := Set.ext (fun x => by
        simpa only [Y,sq_abs,mem_setOf_eq] using eq (abs x) (abs_nonneg x))
      rw [eqX,eqY]
      exact (meshNoise_tail hν hg hε h N r (Real.sqrt_nonneg _)).trans
        (mul_le_mul_left (show (4*(Fintype.card (Fin N × BathPort M):ℝ≥0∞))≤K by dsimp [K]; simp) _)
    · have eq : {x | t<Y x}=univ := eq_univ_of_forall (fun x => (lt_of_not_ge ht).trans_le
        (Real.one_le_exp (mul_nonneg hb0.le (sq_nonneg x))))
      rw [eq,measure_univ,mul_one]
      exact (prob_le_one).trans (by simp [K])
  refine ⟨hX.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hx).mpr ?_⟩
  rw [lintegral_eq_lintegral_meas_lt P hx hX.aemeasurable]
  apply lt_of_le_of_lt (lintegral_mono tail)
  rw [lintegral_const_mul' K _ hK,←lintegral_eq_lintegral_meas_lt G hy hY.aemeasurable]
  exact ENNReal.mul_lt_top hK.lt_top ((hasFiniteIntegral_iff_ofReal hy).mp hi.2)

end
end SlabHeat3D
