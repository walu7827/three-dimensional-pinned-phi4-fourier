import SlabHeat3D.PortReading
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem centered_l2_map (x : Lp ℝ 2 μ) (h : HasGaussianLaw (⇑x) μ)
    (m : (∫ w, x w ∂μ)=0) :
    μ.map (⇑x)=gaussianReal 0 (‖x‖^2).toNNReal := by
  rw [h.map_eq_gaussianReal,variance_of_integral_eq_zero h.aemeasurable m,m,
    ←real_inner_self_eq_norm_sq,L2.inner_def]
  simp_rw [sq]
  rfl

/-- Closure under mean-square limits, also at zero variance. -/
theorem gaussian_l2_limit {x : ℕ → Lp ℝ 2 μ} {y : Lp ℝ 2 μ}
    (h : Tendsto x atTop (𝓝 y)) (g : ∀ n, HasGaussianLaw (⇑(x n)) μ)
    (m : ∀ n, (∫ w, x n w ∂μ)=0) :
    μ.map (⇑y)=gaussianReal 0 (‖y‖^2).toNNReal := by
  obtain ⟨k,hk,lim⟩ := (tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae
  apply Measure.ext_of_charFun
  funext t
  let e := fun r : ℝ => Complex.exp ((⟪r,t⟫_ℝ : ℂ)*Complex.I)
  have ce : Continuous e := by unfold e; fun_prop
  have eq (z : Lp ℝ 2 μ) : charFun (μ.map (⇑z)) t=∫ w, e (z w) ∂μ :=
    (charFun_apply t).trans (integral_map (Lp.aestronglyMeasurable z).aemeasurable
      ce.aestronglyMeasurable)
  have a : Tendsto (fun n => charFun (μ.map (⇑(x (k n)))) t) atTop
      (𝓝 (charFun (μ.map (⇑y)) t)) := by
    simp_rw [eq]
    apply tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => ce.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _))
      (integrable_const _)
    · exact fun n => ae_of_all _ fun w => (Complex.norm_exp_ofReal_mul_I _).le
    filter_upwards [lim] with w hw
    exact (ce.tendsto _).comp hw
  have c : Continuous (fun z : Lp ℝ 2 μ => charFun (gaussianReal 0 (‖z‖^2).toNNReal) t) := by
    simp_rw [charFun_gaussianReal,Real.coe_toNNReal _ (sq_nonneg _)]
    fun_prop
  simp_rw [fun n => centered_l2_map (x n) (g n) (m n)] at a
  exact tendsto_nhds_unique a ((c.tendsto y).comp (h.comp hk.tendsto_atTop))

omit [IsProbabilityMeasure μ] in
theorem l2_sum_ae {ι : Type*} (s : Finset ι) (v : ι → Lp ℝ 2 μ) (f : ι → Ω → ℝ)
    (e : ∀ i, ⇑(v i)=ᵐ[μ] f i) :
    ⇑(∑ i ∈ s, v i)=ᵐ[μ] (fun w => ∑ i ∈ s, f i w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Lp.coeFn_zero ℝ 2 μ
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (v i) (∑ j ∈ s, v j),e i,ih] with w a b c
    rw [a,Pi.add_apply,b,c]


end
end SlabHeat3D
