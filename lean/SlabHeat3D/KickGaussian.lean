import SlabHeat3D.FirstWindowDrift
import SlabHeat3D.FullBathBalance
import Mathlib.MeasureTheory.Group.LIntegral
/-! Gaussian momentum shifts on the original finite slab. -/
namespace SlabHeat3D
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators Topology
noncomputable section
variable {n M : ℕ} [NeZero M]

/-- Likelihood ratio at momentum p when a standard normal acquires
an extra independent centered Gaussian variance b. -/
def kickFactor (b p : ℝ) : ℝ :=
  (Real.sqrt (1+b))⁻¹ * Real.exp (p^2*b/(2*(1+b)))

private def portTilt (a p u : ℝ) : ℝ := Real.exp (p*(a*u)-(a*u)^2/2)

private theorem portTilt_integral (a p : ℝ) :
    (∫ u, portTilt a p u ∂gaussianReal 0 1) = kickFactor (a^2) p := by
  let s := 1+a^2
  have hs : 0<s := by dsimp [s]; positivity
  let v : ℝ≥0 := ⟨s⁻¹,inv_nonneg.mpr hs.le⟩
  let m := a*p/s
  have hv : v≠0 := by intro he; have := congrArg NNReal.toReal he; change s⁻¹=0 at this; exact (inv_ne_zero hs.ne') this
  have hcoef : (Real.sqrt (2*Real.pi))⁻¹ =
      (Real.sqrt s)⁻¹ * (Real.sqrt (2*Real.pi*(v:ℝ)))⁻¹ := by
    change _ = _ * (Real.sqrt (2*Real.pi*s⁻¹))⁻¹
    rw [Real.sqrt_mul (by positivity : 0≤2*Real.pi),Real.sqrt_inv]
    field_simp [ne_of_gt (Real.sqrt_pos.2 hs),ne_of_gt (Real.sqrt_pos.2 (by positivity : 0<2*Real.pi))]
  have he (u) : gaussianPDFReal 0 1 u * portTilt a p u =
      kickFactor (a^2) p * gaussianPDFReal m v u := by
    unfold gaussianPDFReal portTilt kickFactor
    simp only [NNReal.coe_one,mul_one,sub_zero]
    rw [show 1+a^2=s from rfl,hcoef]
    have ht : -(u^2)/2+(p*(a*u)-(a*u)^2/2) = p^2*a^2/(2*s) + -(u-m)^2/(2*(v:ℝ)) := by
      change _ = _ + _/(2*s⁻¹)
      dsimp only [m]; field_simp [hs.ne']; dsimp [s]; ring
    calc
      _ = (Real.sqrt s)⁻¹ * (Real.sqrt (2*Real.pi*(v:ℝ)))⁻¹ * Real.exp (-(u^2)/2+(p*(a*u)-(a*u)^2/2)) := by rw [Real.exp_add]; ring
      _ = _ := by rw [ht,Real.exp_add]; ring
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,integral_withDensity_eq_integral_toReal_smul
    (measurable_gaussianPDF _ _) (ae_of_all _ (fun _ => by exact ENNReal.ofReal_lt_top))]
  simp only [gaussianPDF,ENNReal.toReal_ofReal (gaussianPDFReal_nonneg ..),smul_eq_mul]
  simp_rw [he]
  rw [integral_const_mul,integral_gaussianPDFReal_eq_one m hv,mul_one]

/-- The density on all physical port momenta, relative to the initial Gibbs law. -/
def kickDensity (d h : ℝ) (x : Phase n M) :=
  ∏ i : BathPort M, kickFactor (h*(portAmp d i)^2) (x.2 (heatSite i))

private theorem exp_sum_tilt (a p : BathPort M → ℝ) (w : BathPort M → ℝ) :
    ENNReal.ofReal (Real.exp (∑ i, (p i*(a i*w i)-(a i*w i)^2/2))) =
      ENNReal.ofReal (∏ i,portTilt (a i) (p i) (w i)) := by rw [Real.exp_sum]; rfl

theorem reservoir_tilt_integral (a p : BathPort M → ℝ) :
    (∫⁻ w, ENNReal.ofReal (Real.exp (∑ i,(p i*(a i*w i)-(a i*w i)^2/2))) ∂reservoirNormals M) =
      ENNReal.ofReal (∏ i,kickFactor ((a i)^2) (p i)) := by
  letI : IsProbabilityMeasure (reservoirNormals M) := by unfold reservoirNormals; infer_instance
  have hi (i : BathPort M) : Integrable (portTilt (a i) (p i)) (gaussianReal 0 1) := by
    apply Integrable.mono' (integrable_const (Real.exp ((p i)^2/2))) (by unfold portTilt; fun_prop)
    exact ae_of_all _ fun u => by
      unfold portTilt; rw [Real.norm_of_nonneg (Real.exp_pos _).le]; apply Real.exp_le_exp.mpr; nlinarith [sq_nonneg (p i-a i*u)]
  have hp := Integrable.fintype_prod (μ:=fun _ : BathPort M => gaussianReal 0 1) hi
  simp_rw [exp_sum_tilt]
  unfold reservoirNormals
  rw [←ofReal_integral_eq_lintegral_ofReal hp (ae_of_all _ fun w => Finset.prod_nonneg fun i _ => (Real.exp_pos _).le)]
  rw [integral_fintype_prod_eq_prod]; simp_rw [portTilt_integral]

end
end SlabHeat3D
