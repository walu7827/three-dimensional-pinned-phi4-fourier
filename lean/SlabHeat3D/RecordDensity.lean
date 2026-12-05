import SlabHeat3D.NativeInnerComparison
import SlabHeat3D.RecordTimes
import SlabHeat3D.MiddleWeight
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
open scoped FourierTransform Interval
open Real (sinc)

/-- Angular-frequency density in R3 (17). Real.sinc takes value one at zero. -/
def recordDensity (t x : ℝ) := t/(2*π)*sinc (t*x/2)^2

def recordFrequency (t : ℝ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (recordDensity t x))

theorem record_density_nonneg {t : ℝ} (p : 0≤t) (x : ℝ) : 0≤recordDensity t x := by
  unfold recordDensity
  positivity

theorem record_density_cont (t : ℝ) : Continuous (recordDensity t) := by
  unfold recordDensity
  exact continuous_const.mul ((Real.continuous_sinc.comp
    ((continuous_const.mul continuous_id').div_const _)).pow _)

theorem sinc_square_bound (x : ℝ) : sinc (x/2)^2*(1+x^2)≤5 := by
  have a : sinc (x/2)^2≤1 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sinc_le_one (x/2)) 2
  have b : sinc (x/2)^2*x^2≤4 := by
    by_cases e : x=0
    · simp [e]
    rw [Real.sinc_of_ne_zero (div_ne_zero e (by norm_num))]
    have h : Real.sin (x/2)^2≤1 := by
      simpa using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_one (x/2)) 2
    calc
      _ = 4*Real.sin (x/2)^2 := by field_simp; ring
      _ ≤ 4 := by linarith only [h]
  linarith only [a,b]

theorem sinc_square_integrable : Integrable (fun x : ℝ => sinc (x/2)^2) := by
  refine (integrable_inv_one_add_sq.const_mul 5).mono'
    (((Real.continuous_sinc.comp (continuous_id'.div_const 2)).pow 2).aestronglyMeasurable) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←div_eq_mul_inv]
  exact (le_div_iff₀ (by positivity)).mpr (sinc_square_bound x)

theorem record_density_integrable {t : ℝ} (p : 0<t) : Integrable (recordDensity t) :=
  ((integrable_comp_mul_left_iff _ p.ne').2 sinc_square_integrable).const_mul _

theorem record_frequency_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t : ℝ} (p : 0<t) (f : ℝ → E) :
    (∫ x,f x ∂recordFrequency t)=∫ x,recordDensity t x • f x := by
  rw [recordFrequency,integral_withDensity_eq_integral_toReal_smul
    (record_density_cont t).measurable.ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  exact integral_congr_ae (ae_of_all _ fun x => by
    simp only [ENNReal.toReal_ofReal (record_density_nonneg p.le x)])

end
end SlabHeat3D
