import SlabHeat3D.HistoryMeasurable
import SlabHeat3D.CollisionAmplitudeLimit
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000


def legFactor (ν : ℝ) (k : FreeWaves) (i : Fin 4) :=
  (waveSign (collisionSigns i):ℂ)*bareFrequency ν (0,collisionWaves k i)

def historyDenominator (ν : ℝ) (k : FreeWaves) :=
  ∏ i,(bareFrequency ν (0,collisionWaves k i):ℂ)^2

/-- Integrand of the original bilinear q₃ with either phase or step
tests of the same signed histories. The coefficient stays outside. -/
def historyKernel (ν ℓ X : ℝ) (F G : ℝ → ℂ) (k : FreeWaves) :=
  collisionDifference ν (fun w => faceRead ν ℓ X w true F) k*
  collisionDifference ν (fun w => faceRead ν ℓ X w false G) k/historyDenominator ν k

private theorem leg_frequency_cont (ν : ℝ) (i : Fin 4) :
    Continuous (fun k => (bareFrequency ν (0,collisionWaves k i):ℂ)) :=
  Complex.continuous_ofReal.comp ((dispersion_cont ν).comp
    (continuous_const.prodMk (collision_leg_cont i)))

private theorem leg_cont (ν : ℝ) (i : Fin 4) :
    Continuous (fun k => legFactor ν k i) :=
  continuous_const.mul (leg_frequency_cont ν i)

private theorem denominator_cont (ν : ℝ) : Continuous (historyDenominator ν) :=
  continuous_finset_prod _ fun i _ => (leg_frequency_cont ν i).pow 2

theorem history_kernel_measurable {Z : Type} [MeasurableSpace Z] {ν : ℝ} (p : 0<ν)
    (ℓ : ℝ) {X : Z → ℝ} {k : Z → FreeWaves} (mx : Measurable X) (mk : Measurable k)
    {F G : Z → ℝ → ℂ} (mf : Measurable (Function.uncurry F)) (mg : Measurable (Function.uncurry G))
    (bf : ∀ z u,‖F z u‖≤1) (bg : ∀ z u,‖G z u‖≤1) :
    Measurable (fun z => historyKernel ν ℓ (X z) (F z) (G z) (k z)) := by
  have h (s : Bool) {f : Z → ℝ → ℂ} (m : Measurable (Function.uncurry f)) (b : ∀ z u,‖f z u‖≤1) :
      Measurable (fun z => collisionDifference ν (fun w => faceRead ν ℓ (X z) w s (f z)) (k z)) :=
    Finset.univ.measurable_sum fun i _ => ((leg_cont ν i).measurable.comp mk).mul
      (face_read_measurable p ℓ mx ((collision_leg_cont i).measurable.comp mk) s m b)
  exact ((h true mf bf).mul (h false mg bg)).div ((denominator_cont ν).measurable.comp mk)

/-- A common integrable majorant on every finite product of the record,
position and resonance measures. Pinning keeps the denominator nonzero. -/
theorem history_kernel_bound {ν : ℝ} (p : 0<ν) :
    ∃ C : ℝ,∀ (ℓ X : ℝ) (F G : ℝ → ℂ), (∀ u,‖F u‖≤1) → (∀ u,‖G u‖≤1) →
      ∀ k,‖historyKernel ν ℓ X F G k‖≤C := by
  let A (k : FreeWaves) := ∑ i,‖legFactor ν k i‖
  have a : Continuous A := continuous_finset_sum _ fun i _ => (leg_cont ν i).norm
  have d (k) : historyDenominator ν k≠0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ =>
      pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (bare_frequency_pos p _).ne')
  have c := (a.mul a).div (denominator_cont ν).norm (fun k => norm_ne_zero_iff.mpr (d k))
  obtain ⟨C,b⟩ := isCompact_univ.exists_bound_of_continuousOn c.continuousOn
  refine ⟨C,?_⟩
  intro ℓ X F G u v k
  have h (s : Bool) {f : ℝ → ℂ} (t : ∀ x,‖f x‖≤1) :
      ‖collisionDifference ν (fun w => faceRead ν ℓ X w s f) k‖≤A k := by
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i _
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) ((face_read_bound p ℓ X _ s t).trans (by norm_num))
  rw [historyKernel,norm_div,norm_mul]
  exact (div_le_div_of_nonneg_right
    (mul_le_mul (h true u) (h false v) (norm_nonneg _) ((norm_nonneg _).trans (h true u)))
    (norm_nonneg _)).trans ((le_abs_self _).trans (b k (Set.mem_univ k)))

end
end SlabHeat3D
