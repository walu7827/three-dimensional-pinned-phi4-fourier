import SlabHeat3D.ForceClockParts
import SlabHeat3D.PhysicalLayerLimit
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Interval ContDiff FourierTransform

/-- Numerical majorant in the final sentence after R13 (114).
The shift is 0 on the face and 1 for a packet. -/
def forceWeight (a : ℝ) (ε : ℕ → ℝ) (b : ℕ → ℝ → ℂ) (n : ℕ) (η : ℝ) :=
  ‖b n η‖*(min 1 ((a+|η|)/n)+ε n^2)

theorem force_average_limit {ℓ a : ℝ} (pa : 0≤a) (ua : a≤1)
    (ε : ℕ → ℝ) (he : ∀ n,0≤ε n)
    (scale : Tendsto (fun n : ℕ => (n:ℝ)*ε n^2) atTop (𝓝 ℓ))
    (r : ℕ → ℝ) (pr : ∀ n,0≤r n) (ur : ∀ n,0<n → r n≤2*n)
    (b : ℕ → ℝ → ℂ) (ib : ∀ n,Integrable (b n))
    {w : ℝ → ℝ} (iw : Integrable w) (bw : ∀ n η,‖b n η‖*(1+|η|)≤w η) :
    (∀ n,Integrable (forceWeight a ε b n)) ∧
    Tendsto (fun n => r n*ε n*(∫ η,forceWeight a ε b n η)) atTop (𝓝 0) := by
  have pos (n η) : 0≤forceWeight a ε b n η := by unfold forceWeight; positivity
  have i (n) : Integrable (forceWeight a ε b n) := by
    have c : Continuous (fun η : ℝ => min 1 ((a+|η|)/n)+ε n^2) :=
      (continuous_const.min ((continuous_const.add continuous_abs).div_const _)).add continuous_const
    refine ((ib n).norm.mul_const (1+ε n^2)).mono'
      ((ib n).norm.aestronglyMeasurable.mul c.aestronglyMeasurable) ?_
    filter_upwards with η
    rw [Real.norm_eq_abs,abs_of_nonneg (pos n η)]
    exact mul_le_mul_of_nonneg_left (add_le_add (min_le_left _ _) le_rfl) (norm_nonneg _)
  refine ⟨i,?_⟩
  have z := (((flight_coupling_limits he scale).1.const_mul 2).mul
    (scale.const_add 1)).mul_const (∫ η,w η)
  simp only [mul_zero,zero_mul] at z
  refine squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (mul_nonneg (pr n) (he n))
    (integral_nonneg (pos n))) ?_ z
  filter_upwards [eventually_gt_atTop 0] with n hn
  have p : (0:ℝ)<n := by exact_mod_cast hn
  rw [←integral_const_mul,←integral_const_mul]
  refine integral_mono ((i n).const_mul _) (iw.const_mul _) (fun η => ?_)
  have v : min 1 ((a+|η|)/n)+ε n^2≤(1+|η|)/n+(1+|η|)*ε n^2 := by
    refine add_le_add ((min_le_right _ _).trans (div_le_div_of_nonneg_right
      (add_le_add ua le_rfl) p.le)) ?_
    nlinarith [mul_nonneg (abs_nonneg η) (sq_nonneg (ε n))]
  have ep := he n
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (ur n hn) ep) (pos n η)).trans ?_
  unfold forceWeight
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left v (norm_nonneg _))
    (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (bw n η) (by positivity))
  apply le_of_eq
  field_simp

end
end SlabHeat3D
