import SlabHeat3D.BathIncrements
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory

variable {M : ℕ} [NeZero M]
abbrev BathL2 (M : ℕ) [NeZero M] := Lp ℝ 2 (bathLaw M)

def portValue (o : BathPort M) (t : ℝ) (w : BathSample M) :=
  bathPath o w t.toNNReal

omit [NeZero M] in
theorem port_value_measurable (o : BathPort M) (t : ℝ) : Measurable (portValue o t) :=
  (measurable_pi_apply _).comp (measurable_bathPath o)

omit [NeZero M] in
theorem port_value_continuous (o : BathPort M) (w : BathSample M) :
    Continuous (fun t => portValue o t w) :=
  (continuous_brownian (w o)).comp continuous_real_toNNReal

theorem port_value_mean (o : BathPort M) (t : ℝ) :
    (∫ w, portValue o t w ∂bathLaw M)=0 :=
  (bathPath_isBrownian o).toIsPreBrownian.integral_eval _

theorem port_value_mem (o : BathPort M) (t : ℝ) : MemLp (portValue o t) 2 (bathLaw M) :=
  ((bathPath_isBrownian o).toIsPreBrownian.isGaussianProcess.hasGaussianLaw_eval
    t.toNNReal).memLp (by norm_num)

def portL2 (o : BathPort M) (t : ℝ) : BathL2 M := (port_value_mem o t).toLp _

theorem port_l2_ae (o : BathPort M) (t : ℝ) :
    ⇑(portL2 o t)=ᵐ[bathLaw M] portValue o t := (port_value_mem o t).coeFn_toLp

theorem port_inner (o p : BathPort M) (s t : ℝ) :
    ⟪portL2 o s,portL2 p t⟫_ℝ=
      if o=p then min (max s 0) (max t 0) else 0 := by
  rw [L2.inner_def]
  trans ∫ w, portValue o s w*portValue p t w ∂bathLaw M
  · apply integral_congr_ae
    filter_upwards [port_l2_ae o s,port_l2_ae p t] with w a b
    rw [a,b,real_inner_comm]
    rfl
  by_cases e : o=p
  · subst p
    have h := (bathPath_isBrownian o).toIsPreBrownian
    have k := h.covariance_eval s.toNNReal t.toNNReal
    rw [covariance,h.integral_eval,h.integral_eval] at k
    simpa [portValue,Real.coe_toNNReal'] using k
  rw [if_neg e]
  have i : IndepFun (portValue o s) (portValue p t) (bathLaw M) :=
    (bathPaths_independent.indepFun e).comp (measurable_pi_apply _) (measurable_pi_apply _)
  rw [i.integral_fun_mul_eq_mul_integral (port_value_measurable o s).aestronglyMeasurable
    (port_value_measurable p t).aestronglyMeasurable,port_value_mean,zero_mul]

theorem port_l2_continuous (o : BathPort M) : Continuous (portL2 o) := by
  rw [continuous_iff_continuousAt]
  intro s
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have c : Continuous (fun t => ‖portL2 o t-portL2 o s‖^2) := by
    simp_rw [norm_sub_sq_real,←real_inner_self_eq_norm_sq,port_inner,if_true]
    fun_prop
  have h := (c.sqrt.continuousAt (x:=s)).tendsto
  simpa only [Real.sqrt_sq (norm_nonneg _),sub_self,norm_zero,zero_pow (by decide : 2≠0),Real.sqrt_zero] using h


end
end SlabHeat3D
