import SlabHeat3D.Preparation
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Calculus.Deriv.Pi

/-! Two integrations by parts on the actual phase space for the response to bath bias. -/
namespace SlabHeat3D
open MeasureTheory
open scoped ContDiff
noncomputable section
variable {n M : ℕ} [NeZero M]

def momentumDirection (s : Site n M) : Phase n M := (0, Pi.single s 1)
def momentumD (s : Site n M) (f : Phase n M → ℝ) (x : Phase n M) : ℝ :=
  fderiv ℝ f x (momentumDirection s)

private theorem smoothD {f : Phase n M → ℝ} (h : ContDiff ℝ ∞ f) (s : Site n M) :
    ContDiff ℝ ∞ (momentumD s f) :=
  (h.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const

omit [NeZero M] in
private theorem compactD {f : Phase n M → ℝ} (h : HasCompactSupport f) (s : Site n M) :
    HasCompactSupport (momentumD s f) := h.fderiv_apply ℝ _

theorem deriv_momentum_slice {f : Phase n M → ℝ} (hf : ContDiff ℝ ∞ f)
    (q p : Field n M) (s : Site n M) (u : ℝ) :
    deriv (fun t => f (q, Function.update p s t)) u =
      momentumD s f (q, Function.update p s u) := by
  exact (((hf.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt u
    ((hasDerivAt_const u q).prodMk (hasDerivAt_update p s u))).deriv

private theorem secondD_weight (ν g ε : ℝ) (s : Site n M) (x : Phase n M) :
    momentumD s (momentumD s (fun y => weight ν g ε y.1 y.2)) x =
      (x.2 s ^ 2 - 1) * weight ν g ε x.1 x.2 := by
  let w := fun y : Phase n M => weight ν g ε y.1 y.2
  have hw : ContDiff ℝ ∞ w := by unfold w weight hamiltonian potential; fun_prop
  have h := weight_hessian ν g ε x.1 x.2 s
  unfold momentumHessianDiag at h
  change deriv (deriv (fun u => w (x.1,Function.update x.2 s u))) (x.2 s) = _ at h
  rw [show deriv (fun u => w (x.1,Function.update x.2 s u)) =
       fun u => momentumD s w (x.1,Function.update x.2 s u) from
         funext (deriv_momentum_slice hw x.1 x.2 s), deriv_momentum_slice (smoothD hw s),
      Function.update_eq_self] at h
  exact h

private theorem ibp {a f : Phase n M → ℝ} (s : Site n M)
    (ha : ContDiff ℝ ∞ a) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    (∫ x, a x * momentumD s f x) = -∫ x, momentumD s a x * f x := by
  letI : (volume : Measure (Field n M)).IsAddHaarMeasure := isAddHaarMeasure_volume_pi _
  letI : (volume : Measure (Phase n M)).IsAddHaarMeasure := by
    change ((volume : Measure (Field n M)).prod volume).IsAddHaarMeasure
    infer_instance
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact ((smoothD ha s).continuous.mul hf.continuous).integrable_of_hasCompactSupport hc.mul_left
  · exact (ha.continuous.mul (smoothD hf s).continuous).integrable_of_hasCompactSupport
      (compactD hc s).mul_left
  · exact (ha.continuous.mul hf.continuous).integrable_of_hasCompactSupport hc.mul_left
  · exact fun x _ => (ha.differentiable (by simp)).differentiableAt
  · exact fun x _ => (hf.differentiable (by simp)).differentiableAt

theorem gibbs_integral_eq {ν g ε : ℝ} (hν : 0 < ν) (hg : 0 ≤ g) (hε : 0 ≤ ε)
    (f : Phase n M → ℝ) :
    (∫ x, f x ∂gibbs n M ν g ε) =
      (∫ x : Phase n M, weight ν g ε x.1 x.2 * f x) / partition n M ν g ε := by
  let Z := partition n M ν g ε
  have hz : 0 < Z := partition_pos hν hg hε
  have hc := (weight_continuous (n:=n) (M:=M) ν g ε).div_const Z
  rw [gibbs, integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  rw [← integral_div]
  apply integral_congr_ae
  filter_upwards with x
  have hpos : 0 ≤ weight ν g ε x.1 x.2 / Z := div_nonneg (Real.exp_pos _).le hz.le
  rw [ENNReal.toReal_ofReal hpos, smul_eq_mul]
  dsimp [Z]
  ring

/-- A momentum integration by parts twice, with both expectations in the
normalized interacting Gibbs probability on the whole slab. -/
theorem gibbs_second_momentum {ν g ε : ℝ} (hν : 0 < ν) (hg : 0 ≤ g) (hε : 0 ≤ ε)
    (s : Site n M) {f : Phase n M → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    (∫ x, momentumD s (momentumD s f) x ∂gibbs n M ν g ε) =
      ∫ x, (x.2 s ^ 2 - 1) * f x ∂gibbs n M ν g ε := by
  let w := fun x : Phase n M => weight ν g ε x.1 x.2
  have hw : ContDiff ℝ ∞ w := by unfold w weight hamiltonian potential; fun_prop
  rw [gibbs_integral_eq hν hg hε, gibbs_integral_eq hν hg hε]
  congr 1
  change (∫ x, w x * momentumD s (momentumD s f) x) = _
  rw [ibp s hw (smoothD hf s) (compactD hc s), ibp s (smoothD hw s) hf hc, neg_neg]
  apply integral_congr_ae
  filter_upwards with x
  rw [show momentumD s (momentumD s w) x = _ from secondD_weight ν g ε s x]
  ring

/-- The derivative in d of the diffusion coefficients at the two physical faces. -/
def bathPerturbation (f : Phase n M → ℝ) (x : Phase n M) : ℝ :=
  ((∑ a : Face M, momentumD (left a) (momentumD (left a) f) x) -
    ∑ a : Face M, momentumD (right a) (momentumD (right a) f) x) / 2

theorem gibbs_bathPerturbation {ν g ε : ℝ} (hν : 0 < ν) (hg : 0 ≤ g) (hε : 0 ≤ ε)
    {f : Phase n M → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    (∫ x, bathPerturbation f x ∂gibbs n M ν g ε) =
      ∫ x, sigma x.2 * f x ∂gibbs n M ν g ε := by
  let μ := gibbs n M ν g ε
  letI : IsProbabilityMeasure μ := gibbs_probability hν hg hε
  let A (s : Site n M) := momentumD s (momentumD s f)
  let B (s : Site n M) := fun x : Phase n M => (x.2 s ^ 2 - 1) * f x
  have hA (s) : Integrable (A s) μ :=
    (smoothD (smoothD hf s) s).continuous.integrable_of_hasCompactSupport
      (compactD (compactD hc s) s)
  have hB (s) : Integrable (B s) μ := by
    apply Continuous.integrable_of_hasCompactSupport
    · unfold B
      exact (((continuous_apply s).comp continuous_snd).pow 2 |>.sub continuous_const).mul hf.continuous
    · exact hc.mul_left
  have hI (s) : (∫ x, A s x ∂μ) = ∫ x, B s x ∂μ := gibbs_second_momentum hν hg hε s hf hc
  have faceInt (F : Face M → Site n M) :
      (∫ x, ∑ a, A (F a) x ∂μ) = ∫ x, ∑ a, B (F a) x ∂μ := by
    rw [integral_finset_sum _ (fun i _ => hA (F i)), integral_finset_sum _ (fun i _ => hB (F i))]
    simp_rw [hI]
  change (∫ x, ((∑ a, A (left a) x) - ∑ a, A (right a) x) / 2 ∂μ) = _
  have point (x : Phase n M) : sigma x.2 * f x =
      ((∑ a, B (left a) x) - ∑ a, B (right a) x) / 2 := by
    unfold sigma B
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    ring
  simp_rw [point]
  rw [integral_div, integral_div, integral_sub
    (integrable_finset_sum _ (fun i _ => hA (left i)))
    (integrable_finset_sum _ (fun i _ => hA (right i))), integral_sub
    (integrable_finset_sum _ (fun i _ => hB (left i)))
    (integrable_finset_sum _ (fun i _ => hB (right i))), faceInt left, faceInt right]

end
end SlabHeat3D
