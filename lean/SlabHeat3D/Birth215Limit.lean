import SlabHeat3D.Birth215Leg
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

variable {J Y Z : Type} [Fintype J] [DecidableEq J] [Fintype Y] [Fintype Z]
local notation "G" => Matrix J J ℝ
variable {R : ℝ}
local notation "μ" => volume.restrict (Icc (0:ℝ) R)

/-- For each entry, pass from the Taylor sums to the integral using
the scalar exponential times the original integrable signal. -/
theorem integral_entry215 (A : G) (i j : J) {v : ℝ → ℝ} (cv : Continuous v)
    {B : ℝ} (b : ∀ t ∈ Icc (0:ℝ) R,|v t|≤B) {f : ℝ → ℂ} (hf : Integrable f μ) :
    Tendsto (fun N => ∑ m ∈ Finset.range N,((A^m) i j:ℂ)*
      (∫ t,(term215 m (v t):ℂ)*f t ∂μ)) atTop
        (𝓝 (∫ t,(NormedSpace.exp (v t • A) i j:ℂ)*f t ∂μ)) := by
  have c (m : ℕ) : Continuous (fun t => term215 m (v t)) := by unfold term215; fun_prop
  have eq (N : ℕ) :
      (∑ m ∈ Finset.range N,((A^m) i j:ℂ)*(∫ t,(term215 m (v t):ℂ)*f t ∂μ))=
        ∫ t,(partial215 A N (v t) i j:ℂ)*f t ∂μ := by
    simp_rw [←integral_const_mul]
    rw [←integral_finset_sum _ (fun m _ => (mul_time215 hf (c m)).const_mul ((A^m) i j:ℂ))]
    apply integral_congr_ae; filter_upwards with t
    simp only [partial215,Complex.ofReal_sum,Complex.ofReal_mul,sum_mul]
    exact sum_congr rfl fun _ _ => by ac_rfl
  simp_rw [eq]
  apply tendsto_integral_of_dominated_convergence (fun t => Real.exp (B*‖A‖)*‖f t‖)
  · intro N
    apply Integrable.aestronglyMeasurable
    apply mul_time215 hf
    unfold partial215 term215
    fun_prop
  · exact hf.norm.const_mul _
  · intro N
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (partial_bound215 A (b t ht) N i j) (norm_nonneg _)
  · filter_upwards with t
    exact ((Complex.continuous_ofReal.tendsto _).comp (partial_limit215 A (v t) i j)).mul_const _

omit [Fintype Y] [Fintype Z] in
theorem leg_limit215 (e : Y ≃ J × Z) (A : G) {v : ℝ → ℝ} (cv : Continuous v)
    {B : ℝ} (b : ∀ t ∈ Icc (0:ℝ) R,|v t|≤B)
    {F : Y → ℝ → ℂ} (hf : ∀ y,Integrable (F y) μ) (y : Y) :
    Tendsto (fun N => ∑ m ∈ Finset.range N,leg215 e (A^m)
      (fun z => ∫ t,(term215 m (v t):ℂ)*F z t ∂μ) y) atTop
        (𝓝 (∫ t,turn215 e A v F y t ∂μ)) := by
  have d : Continuous (fun t : ℝ => NormedSpace.exp (t • A)) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_exp_smul_const' A t).continuousAt
  unfold turn215 leg215
  have h (j : J) : Integrable (fun t => (NormedSpace.exp (v t • A) (e y).1 j:ℂ)*
      F (e.symm (j,(e y).2)) t) μ :=
    mul_time215 (hf _) (((Matrix.entryLinearMap ℝ ℝ (e y).1 j).toContinuousLinearMap.continuous).comp (d.comp cv))
  rw [integral_finset_sum univ (fun j _ => h j)]
  simp_rw [Finset.sum_comm (s:=Finset.range _) (t:=univ)]
  exact tendsto_finset_sum _ fun j _ => integral_entry215 A (e y).1 j cv b (hf _)

end
end SlabHeat3D.EulerSum
