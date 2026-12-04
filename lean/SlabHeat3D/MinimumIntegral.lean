import SlabHeat3D.BathLagBalance
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory

/-- The response vanishes at its upper endpoint. The derivative is
written with a minus sign because time is measured backwards. -/
structure BackwardResponse (t : ℝ) where
  q : ℝ → ℝ
  p : ℝ → ℝ
  end_zero : q t=0
  deriv : ∀ r, HasDerivAt q (-p r) r
  cont : Continuous p

namespace BackwardResponse
variable {s t : ℝ} (F : BackwardResponse s) (G : BackwardResponse t)

theorem continuous_q : Continuous F.q :=
  continuous_iff_continuousAt.mpr fun r => (F.deriv r).continuousAt

theorem minimum_integral {u : ℝ} (a : 0≤u) (b : u≤t) :
    (∫ r in (0:ℝ)..t, G.p r*min u r)=∫ r in (0:ℝ)..u, G.q r := by
  have c : Continuous (fun r => G.p r*min u r) :=
    G.cont.mul (continuous_const.min continuous_id)
  rw [←intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable 0 u)
    (c.intervalIntegrable u t)]
  have l : (∫ r in (0:ℝ)..u, G.p r*min u r)=∫ r in (0:ℝ)..u, r*G.p r := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le a]
    exact fun r hr => by dsimp only; rw [min_eq_right hr.2,mul_comm]
  have h : (∫ r in u..t, G.p r*min u r)=∫ r in u..t, u*G.p r := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le b]
    exact fun r hr => by dsimp only; rw [min_eq_left hr.1,mul_comm]
  have d (r : ℝ) : HasDerivAt (fun x => -G.q x) (G.p r) r := by
    simpa using (G.deriv r).neg
  rw [l,h,intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun r _ => hasDerivAt_id' r) (fun r _ => d r) intervalIntegrable_const
    (G.cont.intervalIntegrable _ _),intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => d r)
      (G.cont.intervalIntegrable u t),G.end_zero]
  simp only [one_mul,intervalIntegral.integral_neg]
  ring

theorem minimum_pair (a : 0≤s) (b : s≤t) :
    (∫ u in (0:ℝ)..s, F.p u*(∫ r in (0:ℝ)..t, G.p r*min u r))=
      ∫ u in (0:ℝ)..s, F.q u*G.q u := by
  let H := fun u => ∫ r in (0:ℝ)..u, G.q r
  have d (u : ℝ) : HasDerivAt H (G.q u) u :=
    intervalIntegral.integral_hasDerivAt_right (G.continuous_q.intervalIntegrable 0 u)
      G.continuous_q.stronglyMeasurable.stronglyMeasurableAtFilter G.continuous_q.continuousAt
  have e (r : ℝ) : HasDerivAt (fun x => -F.q x) (F.p r) r := by
    simpa using (F.deriv r).neg
  trans ∫ u in (0:ℝ)..s, H u*F.p u
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le a]
    exact fun u hu => by dsimp only; rw [G.minimum_integral hu.1 (hu.2.trans b),mul_comm]
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun r _ => d r)
    (fun r _ => e r) (G.continuous_q.intervalIntegrable _ _) (F.cont.intervalIntegrable _ _),
    F.end_zero,show H 0=0 by simp [H] ]
  simp only [neg_zero,mul_zero,zero_mul,sub_zero,zero_sub,mul_neg,
    intervalIntegral.integral_neg,neg_neg]
  exact intervalIntegral.integral_congr fun r _ => mul_comm _ _

end BackwardResponse


end
end SlabHeat3D
