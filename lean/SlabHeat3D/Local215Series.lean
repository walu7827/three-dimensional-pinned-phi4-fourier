import SlabHeat3D.Read192Roots
import Mathlib.Analysis.Analytic.Binomial
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open Polynomial

/-- On the common positive spectral interval, truncate the binomial
series before degree d. At d=0 the approximant is exactly zero. -/
theorem series215 {u v : ℝ} (hu : 0<u) (hv : 0≤v) (b : ℝ) :
    ∃ q ∈ Ioo (0:ℝ) 1,∃ L>0,∀ d : ℕ,∃ P : Polynomial ℝ,
      (P=0 ∨ P.natDegree<d) ∧ ∀ x ∈ Icc u v,|x^b-P.eval x|≤L*q^d := by
  let R := u+v+1
  have rp : 0<R := by unfold R; linarith
  have ur : u<R := by unfold R; linarith
  let r : ℝ≥0 := ⟨1-u/R/2,by have := (div_lt_one rp).mpr ur; linarith⟩
  have lt : (r:ℝ≥0∞)<1 := ENNReal.coe_lt_one_iff.mpr (NNReal.coe_lt_one.mp (by
    change 1-u/R/2<1
    have := div_pos hu rp
    linarith))
  obtain ⟨q,hq,L,lp,h⟩ := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero
    (a:=b)).uniform_geometric_approx lt
  let F := binomialSeries ℝ b
  let Y : Polynomial ℝ := C R⁻¹ * X - 1
  have dy : Y.natDegree≤1 := (natDegree_sub_le _ _).trans
    (max_le ((natDegree_C_mul_le _ _).trans (by simp)) (by simp))
  have bp := Real.rpow_pos_of_pos rp b
  refine ⟨q,hq,R^b*L,mul_pos bp lp,fun d => ?_⟩
  let P := ∑ i ∈ Finset.range d,C (R^b*F.coeff i)*Y^i
  refine ⟨P,?_,fun x hx => ?_⟩
  · by_cases z : d=0
    · left; simp [P,z]
    right
    have w : P.natDegree≤d-1 := natDegree_sum_le_of_forall_le _ _ fun i hi =>
      (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans
        ((Nat.mul_le_mul_left i dy).trans (by have := mem_range.mp hi; omega)))
    omega
  · let y := x/R-1
    have xr : x<R := by unfold R; linarith [hx.2]
    have m : y ∈ Metric.ball (0:ℝ) r := by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]
      change -(1-u/R/2)<x/R-1 ∧ x/R-1<1-u/R/2
      constructor <;> linarith [div_pos hu rp,div_le_div_of_nonneg_right hx.1 rp.le,
        (div_lt_one rp).mpr xr,(div_lt_one rp).mpr ur]
    have e : P.eval x=R^b*F.partialSum d y := by
      simp only [P,eval_finset_sum,eval_mul,eval_C,eval_pow,Y,eval_sub,eval_X,eval_one,
        FormalMultilinearSeries.partialSum,FormalMultilinearSeries.apply_eq_pow_smul_coeff,
        smul_eq_mul,mul_sum]
      apply sum_congr rfl; intro i _
      unfold y; ring
    have t : x^b=R^b*(1+y)^b := by
      have z : 1+y=x/R := by unfold y; ring
      rw [z,←Real.mul_rpow rp.le (div_nonneg (hu.le.trans hx.1) rp.le),
        show R*(x/R)=x by field_simp]
    have w := h y m d
    rw [zero_add,Real.norm_eq_abs] at w
    rw [e,t,←mul_sub,abs_mul,abs_of_pos bp,mul_assoc]
    exact mul_le_mul_of_nonneg_left w bp.le

end
end SlabHeat3D.EulerSum
