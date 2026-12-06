import SlabHeat3D.Balance224Physical
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192
open scoped ContDiff
open PacketTopology Fin.CommRing
open scoped Real SchwartzMap FourierTransform ComplexConjugate

theorem initial225 {a C x y : ℝ} (ap : 0<a) (cp : 0≤C) (xp : 0≤x) (yp : 0≤y)
    (h : a/2*x^2+y≤C*x) :
    x≤2*C/a ∧ y≤C*(2*C/a) := by
  have u : x≤2*C/a := by
    rw [le_div_iff₀ ap]
    rcases xp.eq_or_lt with e|e
    · rw [←e,zero_mul]; positivity
    · apply le_of_mul_le_mul_right _ e
      linarith
  exact ⟨u,le_trans (by linarith [mul_nonneg ap.le (sq_nonneg x)] : y≤C*x)
    (mul_le_mul_of_nonneg_left u cp)⟩

theorem step225 {a c x y z : ℝ} (ap : 0<a) (cp : 0<c) (yp : 0≤y)
    (h : a/2*x^2+y≤z) (loss : y≤c*x^2) :
    y≤z/(1+a/(2*c)) ∧ x^2≤2*z/a := by
  constructor
  · rw [le_div_iff₀ (by positivity : 0<1+a/(2*c)),mul_add,mul_one,←mul_div_assoc]
    have e : y*a/(2*c)≤a/2*x^2 := by
      rw [div_le_iff₀ (by positivity : 0<2*c)]
      linarith only [mul_le_mul_of_nonneg_right loss ap.le]
    linarith only [h,e]
  · rw [le_div_iff₀ ap]
    linarith

end
end SlabHeat3D.EulerSum
