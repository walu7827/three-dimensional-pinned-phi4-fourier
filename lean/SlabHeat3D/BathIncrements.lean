import SlabHeat3D.FilteredBath
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! Conditional first and second moments in the actual prepared filtration.
The duration can be zero and distinct ports include opposite faces. -/
namespace SlabHeat3D
open MeasureTheory ProbabilityTheory MeasurableSpace Filter
open scoped NNReal ProbabilityTheory
noncomputable section
variable {n M : ℕ} [NeZero M]
def bathIncrement (i : BathPort M) (s h : ℝ≥0) (z : PreparedSample n M) : ℝ :=
  portBrownian i (s+h) z - portBrownian i s z

omit [NeZero M] in
theorem bathIncrement_measurable (i : BathPort M) (s h : ℝ≥0) :
    Measurable (bathIncrement (n:=n) i s h) :=
  ((measurable_brownian _).sub (measurable_brownian _)).comp ((measurable_pi_apply i).comp measurable_snd)

variable {ν g ε : ℝ} (hν : 0 < ν) (hg : 0 ≤ g) (hε : 0 ≤ ε)
include hν hg hε
local notation "P" => preparedLaw n M ν g ε
local notation "ℱ" => bathFiltration n M

theorem bathIncrement_law (i : BathPort M) (s h : ℝ≥0) :
    HasLaw (bathIncrement i s h) (gaussianReal 0 h) P :=
  hasLaw_eval_gaussianLimit.comp ((measurePreserving_eval (fun _ : BathPort M => gaussianLimit) i).hasLaw.comp
    (futureBath_hasLaw hν hg hε s))

theorem bathIncrement_indep (s h : ℝ≥0) (i j : BathPort M) (hij : i ≠ j) :
    IndepFun (bathIncrement i s h) (bathIncrement j s h) P :=
  ((prepared_ports_independent hν hg hε).indepFun hij).comp
    ((measurable_pi_apply (s+h)).sub (measurable_pi_apply s))
    ((measurable_pi_apply (s+h)).sub (measurable_pi_apply s))

theorem increment_mean (i : BathPort M) (s h : ℝ≥0) : ∫ z, bathIncrement i s h z ∂P = 0 := by
  rw [(bathIncrement_law hν hg hε i s h).integral_eq, integral_id_gaussianReal]

theorem increment_cross_moment (s h : ℝ≥0) (i j : BathPort M) :
    (∫ z, bathIncrement i s h z * bathIncrement j s h z ∂P) = if i = j then (h:ℝ) else 0 := by
  classical
  by_cases hij : i=j
  · subst j
    rw [if_pos rfl]
    have hl := bathIncrement_law (n:=n) hν hg hε i s h
    have he := hl.integral_comp (f:=fun x : ℝ => x^2) (by fun_prop)
    change (∫ z, bathIncrement i s h z ^ 2 ∂P) = _ at he
    simp_rw [← sq]
    rw [he]
    have hv := variance_of_integral_eq_zero (μ:=gaussianReal 0 h) (X:=id) measurable_id.aemeasurable
      (integral_id_gaussianReal (μ:=0) (v:=h))
    exact hv.symm.trans variance_id_gaussianReal
  · rw [if_neg hij,(bathIncrement_indep hν hg hε s h i j hij).integral_fun_mul_eq_mul_integral
        (bathIncrement_measurable i s h).aestronglyMeasurable (bathIncrement_measurable j s h).aestronglyMeasurable,
      increment_mean hν hg hε,zero_mul]

theorem future_indep_past {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (s : ℝ≥0) {F : BathSample M → α} (hF : Measurable F) {A : PreparedSample n M → β}
    (hA : Measurable[ℱ s] A) : IndepFun A (F ∘ futureBath s) P := by
  apply (IndepFun_iff_Indep ..).mpr
  apply Indep.symm
  apply indep_of_indep_of_le_right _ hA.comap_le
  apply indep_of_indep_of_le_left (futureBath_indep_filtration hν hg hε s)
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hF.comap_le

private theorem future_condExp (s : ℝ≥0) {F : BathSample M → ℝ} (hF : Measurable F) :
    P[F ∘ futureBath s | ℱ s] =ᵐ[P] fun _ => ∫ z, F (futureBath s z) ∂P := by
  letI := prepared_probability (n:=n) (M:=M) hν hg hε
  have hfm : Measurable (futureBath (n:=n) (M:=M) s) := by
    apply measurable_pi_lambda; intro i
    apply measurable_pi_lambda; intro u
    exact bathIncrement_measurable i s u
  exact condExp_indep_eq hfm.comap_le ((bathFiltration n M).le s)
    (hF.comp (comap_measurable (futureBath s))).stronglyMeasurable
    (futureBath_indep_filtration hν hg hε s)

theorem condExp_bathIncrement (s h : ℝ≥0) (i : BathPort M) :
    P[bathIncrement i s h | ℱ s] =ᵐ[P] fun _ => (0:ℝ) := by
  have hh := future_condExp (n:=n) hν hg hε s (F:=fun x : BathSample M => x i h)
    ((measurable_pi_apply h).comp (measurable_pi_apply i))
  change _ =ᵐ[P] fun _ => ∫ z, bathIncrement i s h z ∂P at hh
  rwa [increment_mean hν hg hε] at hh

theorem condExp_bathIncrement_cross (s h : ℝ≥0) (i j : BathPort M) :
    P[bathIncrement i s h * bathIncrement j s h | ℱ s] =ᵐ[P]
      fun _ => if i = j then (h:ℝ) else 0 := by
  have ev (a : BathPort M) : Measurable (fun x : BathSample M => x a h) :=
    (measurable_pi_apply h).comp (measurable_pi_apply a)
  have hh := future_condExp (n:=n) hν hg hε s ((ev i).mul (ev j))
  change _ =ᵐ[P] fun _ => ∫ z, bathIncrement i s h z * bathIncrement j s h z ∂P at hh
  rwa [increment_cross_moment hν hg hε] at hh

end
end SlabHeat3D
