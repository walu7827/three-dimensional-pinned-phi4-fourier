import SlabHeat3D.Trajectory
import Mathlib.Analysis.SpecialFunctions.Exponential
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (D : E →L[ℝ] E) (x : E) (w : ℝ → E)

def linearProp (t : ℝ) := NormedSpace.exp (t • D)

theorem linear_prop_continuous : Continuous (linearProp D) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_exp_smul_const D t).continuousAt

omit [CompleteSpace E] in
theorem linear_prop_zero (y : E) : linearProp D 0 y=y := by simp [linearProp]

theorem linear_prop_add (s t : ℝ) (y : E) :
    linearProp D (s+t) y=linearProp D s (linearProp D t y) := by
  let +nondep : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ _
  unfold linearProp
  rw [add_smul,NormedSpace.exp_add_of_commute (((Commute.refl _).smul_left s).smul_right t)]
  rfl

theorem linear_prop_comm (t : ℝ) (y : E) :
    linearProp D t (D y)=D (linearProp D t y) :=
  congrArg (fun L : E →L[ℝ] E => L y)
    ((hasDerivAt_exp_smul_const D t).unique (hasDerivAt_exp_smul_const' D t))

def compensatedState (t : ℝ) :=
  linearProp D t (x+∫ r in (0:ℝ)..t, linearProp D (-r) (D (w r-w 0)))

def forcedState (t : ℝ) := compensatedState D x w t+(w t-w 0)

theorem compensated_derivative (hw : Continuous w) (t : ℝ) :
    HasDerivAt (compensatedState D x w) (D (forcedState D x w t)) t := by
  let f := fun r => linearProp D (-r) (D (w r-w 0))
  have c : Continuous f := ((linear_prop_continuous D).comp continuous_neg).clm_apply
    (D.continuous.comp (hw.sub continuous_const))
  have d := (intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable (μ:=volume) 0 t)
    c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt).const_add x
  have e : HasDerivAt (linearProp D) (D * linearProp D t) t := hasDerivAt_exp_smul_const' D t
  have k := e.clm_apply d
  have a : linearProp D t (f t)=D (w t-w 0) := by
    unfold f
    rw [←linear_prop_add,add_neg_cancel,linear_prop_zero]
  rw [a,ContinuousLinearMap.mul_apply,←map_add] at k
  exact k

theorem forced_continuous (hw : Continuous w) : Continuous (forcedState D x w) :=
  (continuous_iff_continuousAt.mpr fun t => (compensated_derivative D x w hw t).continuousAt).add
    (hw.sub continuous_const)

theorem forced_record (hw : Continuous w) (T : ℝ) :
    IsRecord D w x T (forcedState D x w) := by
  have c := forced_continuous D x w hw
  refine ⟨c.continuousOn,fun t _ => ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => compensated_derivative D x w hw r)
    ((D.continuous.comp c).intervalIntegrable 0 t)]
  have h : compensatedState D x w 0=x := by simp [compensatedState,linear_prop_zero]
  rw [h,forcedState]
  abel

theorem forced_convolution (hw : Continuous w) (t : ℝ) :
    forcedState D x w t=linearProp D t x+
      (∫ r in (0:ℝ)..t, D (linearProp D (t-r) (w r-w 0)))+(w t-w 0) := by
  have c : Continuous (fun r => linearProp D (-r) (D (w r-w 0))) :=
    ((linear_prop_continuous D).comp continuous_neg).clm_apply
      (D.continuous.comp (hw.sub continuous_const))
  rw [forcedState,compensatedState,map_add,
    ←(linearProp D t).intervalIntegral_comp_comm (c.intervalIntegrable 0 t)]
  congr 2
  apply intervalIntegral.integral_congr
  intro r _
  dsimp only
  rw [←linear_prop_add,linear_prop_comm,sub_eq_add_neg t r]


end
end SlabHeat3D
