import SlabHeat3D.Balance225Physical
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

variable {a c ℓ δ : ℝ} {l K : ℕ}

/-- The direction of the logarithmic expansion needed after (225).
Compare to the telescoping increment log ((t+1)/t). The error is
bounded by a constant times t⁻², including the degree offset d. -/
theorem log226 {A d t : ℝ} (large : 10≤A) (dp : 0≤d) (tp : 0<t) :
    10*Real.log ((t+1)/t)≤Real.log (1+A/(t+d))+A*(d+A)*(1/t^2) := by
  have ap : 0<A := by linarith
  have u := Real.log_le_sub_one_of_pos (by positivity : 0<(t+1)/t)
  rw [show (t+1)/t-1=1/t by field_simp; ring] at u
  have v := Real.log_le_sub_one_of_pos (by positivity : 0<(1+A/(t+d))⁻¹)
  rw [Real.log_inv,show (1+A/(t+d))⁻¹-1= -(A/(t+d+A)) by field_simp; ring] at v
  have e : A/t-A/(t+d+A)≤A*(d+A)*(1/t^2) := by
    field_simp
    nlinarith [mul_nonneg ap.le (sq_nonneg (d+A))]
  have h := mul_le_mul_of_nonneg_right large (inv_pos.mpr tp).le
  simp only [div_eq_mul_inv,one_mul] at u v e h ⊢
  linarith only [v,e,u,h]

theorem factor226 {A d t : ℝ} (large : 10≤A) (dp : 0≤d) (tp : 0<t) :
    (t+1)^10≤t^10*((1+A/(t+d))*Real.exp (A*(d+A)*(1/t^2))) := by
  have ap : 0<A := by linarith
  have h := Real.exp_le_exp.mpr (log226 large dp tp)
  rw [Real.exp_add,Real.exp_log (by positivity),
    show (10:ℝ)=((10:ℕ):ℝ) by norm_num,Real.exp_nat_mul,
    Real.exp_log (by positivity),div_pow] at h
  exact (div_le_iff₀' (by positivity : 0<t^10)).mp h

end
end SlabHeat3D.EulerSum
