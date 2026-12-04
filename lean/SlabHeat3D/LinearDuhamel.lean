import SlabHeat3D.ForcedPropagator
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (D : E →L[ℝ] E) (f : ℝ → E)

def linearConvolution (t : ℝ) := ∫ r in (0:ℝ)..t, linearProp D (t-r) (f r)

theorem propagated_factor (hf : Continuous f) (t : ℝ) :
    linearConvolution D f t=linearProp D t (∫ r in (0:ℝ)..t, linearProp D (-r) (f r)) := by
  have c : Continuous (fun r => linearProp D (-r) (f r)) :=
    ((linear_prop_continuous D).comp continuous_neg).clm_apply hf
  rw [←(linearProp D t).intervalIntegral_comp_comm (c.intervalIntegrable 0 t)]
  exact intervalIntegral.integral_congr fun r _ => linear_prop_add D t (-r) _

theorem propagated_derivative (hf : Continuous f) (t : ℝ) :
    HasDerivAt (linearConvolution D f) (D (linearConvolution D f t)+f t) t := by
  have c : Continuous (fun r => linearProp D (-r) (f r)) :=
    ((linear_prop_continuous D).comp continuous_neg).clm_apply hf
  have d := intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable (μ:=volume) 0 t)
    c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt
  have e : HasDerivAt (linearProp D) (D * linearProp D t) t := hasDerivAt_exp_smul_const' D t
  have k := e.clm_apply d
  rw [ContinuousLinearMap.mul_apply,←linear_prop_add D t (-t),add_neg_cancel,linear_prop_zero] at k
  rw [propagated_factor D f hf,show linearConvolution D f=
    (fun s => linearProp D s (∫ r in (0:ℝ)..s, linearProp D (-r) (f r))) from
      funext (propagated_factor D f hf)]
  exact k

/-- A prescribed continuous force may depend on the actual path.
Only its values on the given record are used. -/
theorem linear_duhamel [FiniteDimensional ℝ E] (hf : Continuous f) (x : E)
    {w Y : ℝ → E} (hw : Continuous w) (hy : Continuous Y) {T : ℝ}
    (h : ∀ t ∈ Icc 0 T, Y t=x+(∫ r in (0:ℝ)..t, D (Y r)+f r)+(w t-w 0)) :
    EqOn Y (fun t => forcedState D x w t+linearConvolution D f t) (Icc 0 T) := by
  let P := linearConvolution D f
  have cp : Continuous P :=
    continuous_iff_continuousAt.mpr fun t => (propagated_derivative D f hf t).continuousAt
  have y : IsRecord D w x T (fun t => Y t-P t) := by
    refine ⟨(hy.sub cp).continuousOn,?_⟩
    intro t ht
    have dp : Continuous (fun r => D (P r)) := D.continuous.comp cp
    have dy : Continuous (fun r => D (Y r)) := D.continuous.comp hy
    dsimp only
    have k := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=t)
      (fun r _ => propagated_derivative D f hf r)
      (((D.continuous.comp cp).add hf).intervalIntegrable _ _)
    have z : P 0=0 := by simp [P,linearConvolution]
    change (∫ r in (0:ℝ)..t, D (P r)+f r)=P t-P 0 at k
    rw [z,sub_zero,intervalIntegral.integral_add
      (dp.intervalIntegrable _ _) (hf.intervalIntegrable _ _)] at k
    simp_rw [map_sub]
    rw [h t ht,←k,intervalIntegral.integral_add
      (dy.intervalIntegrable _ _) (hf.intervalIntegrable _ _),
      intervalIntegral.integral_sub (dy.intervalIntegrable _ _)
        (dp.intervalIntegrable _ _)]
    abel
  intro t ht
  exact sub_eq_iff_eq_add.mp (y.eqOn D.contDiff hw (forced_record D x w hw T) ht)


end
end SlabHeat3D
