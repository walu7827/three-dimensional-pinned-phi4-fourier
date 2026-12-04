import SlabHeat3D.PortReading
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory

variable {M : ℕ} [NeZero M]

theorem port_abs_bound (o : BathPort M) (r : ℝ) :
    (∫ w, ‖portValue o r w‖ ∂bathLaw M)≤1+max r 0 := by
  have m := port_value_mem o r
  have k := port_inner o o r r
  rw [if_pos rfl,min_self,L2.inner_def] at k
  have h : (∫ w, portValue o r w^2 ∂bathLaw M)=max r 0 := by
    rw [←k]
    apply integral_congr_ae
    filter_upwards [port_l2_ae o r] with w hw
    rw [hw,sq]
    rfl
  have u := integral_mono (m.integrable (by norm_num)).norm
    ((integrable_const (1:ℝ)).add m.integrable_sq) (fun w => by
      change ‖portValue o r w‖≤1+portValue o r w^2
      rw [Real.norm_eq_abs,abs_le]
      constructor <;> nlinarith [sq_nonneg (portValue o r w-1),sq_nonneg (portValue o r w+1)])
  simpa only [Pi.add_apply,integral_add (integrable_const (1:ℝ)) m.integrable_sq,
    integral_const,probReal_univ,one_smul,h] using u

omit [NeZero M] in
theorem weighted_measurable (o : BathPort M) {f : ℝ → ℝ} (hf : Continuous f) :
    Measurable (Function.uncurry (fun r w => f r*portValue o r w)) :=
  measurable_uncurry_of_continuous_of_measurable
    (fun w => hf.mul (port_value_continuous o w))
    (fun r => measurable_const.mul (port_value_measurable o r))

theorem weighted_fubini (o : BathPort M) {f : ℝ → ℝ} (hf : Continuous f)
    (t : ℝ) {μ : Measure (BathSample M)} [IsFiniteMeasure μ] (hμ : μ≤bathLaw M) :
    Integrable (Function.uncurry (fun r w => f r*portValue o r w))
      ((volume.restrict (Ioc 0 t)).prod μ) := by
  have m := (weighted_measurable o hf).stronglyMeasurable
  refine (integrable_prod_iff m.aestronglyMeasurable).mpr ⟨ae_of_all _ fun r =>
    (((port_value_mem o r).integrable (by norm_num)).mono_measure hμ).const_mul (f r),?_⟩
  have c : Continuous (fun r => ‖f r‖*(1+max r 0)) := by fun_prop
  have i : Integrable _ (volume.restrict (Ioc 0 t)) := c.integrableOn_Ioc
  apply i.mono' (m.norm.integral_prod_right.aestronglyMeasurable)
  refine ae_of_all _ fun r => ?_
  change ‖∫ w, ‖f r*portValue o r w‖ ∂μ‖≤_
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  simp_rw [norm_mul,integral_const_mul]
  exact mul_le_mul_of_nonneg_left ((integral_mono_measure hμ
    (ae_of_all _ fun _ => norm_nonneg _) ((port_value_mem o r).integrable (by norm_num)).norm).trans
    (port_abs_bound o r)) (norm_nonneg _)

def pathPort (o : BathPort M) (f : ℝ → ℝ) (t : ℝ) (w : BathSample M) :=
  ∫ r in (0:ℝ)..t, f r*portValue o r w

theorem path_port_mean (o : BathPort M) {f : ℝ → ℝ} (hf : Continuous f)
    {t : ℝ} (a : 0≤t) : (∫ w, pathPort o f t w ∂bathLaw M)=0 := by
  simp_rw [pathPort,intervalIntegral.integral_of_le a]
  rw [←integral_integral_swap (weighted_fubini o hf t le_rfl)]
  simp_rw [integral_const_mul,port_value_mean,mul_zero,integral_zero]


end
end SlabHeat3D
