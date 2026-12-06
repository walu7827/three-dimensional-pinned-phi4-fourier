import SlabHeat3D.Read193Delay
import SlabHeat3D.Read193Step
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
open scoped Matrix Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {R : ℝ}
local notation "μ" => volume.restrict (Icc (0:ℝ) R)

/-- The two uses of the old-leg square average in (193). The first
bound propagates the uniform delay estimate. The second one vanishes
even at h=0 as the board grows. -/
theorem square193 {n : ℕ} (hn : 0<n) (hr : 0≤R) (le : R≤n) {A h : ℝ}
    (ap : 0≤A) (hp : 0≤h) {f : ℝ → ℝ} (cf : Continuous f)
    (pos : ∀ t,0≤f t)
    (bound : ∀ t ∈ Icc (0:ℝ) R,Real.sqrt n*f t≤A*delay193 (t+h)) :
    Real.sqrt (∫ t,f t^2 ∂μ)≤A*delay193 h ∧
    Real.sqrt (∫ t,f t^2 ∂μ)≤A*oldFactor193 n := by
  have np : 0<(n:ℝ) := by positivity
  have sn := Real.sqrt_pos.mpr np
  have i : Integrable (fun t => f t^2) μ := (cf.pow 2).continuousOn.integrableOn_compact isCompact_Icc
  have cmp (g : ℝ → ℝ) (ig : Integrable (fun t => g t^2) μ)
      (ht : ∀ t ∈ Icc (0:ℝ) R,delay193 (t+h)≤g t) :
      (n:ℝ)*(∫ t,f t^2 ∂μ)≤A^2*(∫ t,g t^2 ∂μ) := by
    rw [←integral_const_mul,←integral_const_mul]
    apply integral_mono_ae (i.const_mul _) (ig.const_mul _)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t u
    have v := pow_le_pow_left₀ (mul_nonneg sn.le (pos t))
      ((bound t u).trans (mul_le_mul_of_nonneg_left (ht t u) ap)) 2
    rwa [mul_pow,mul_pow,Real.sq_sqrt np.le] at v
  constructor
  · have p := cmp (fun _ => delay193 h) (integrable_const _)
      (fun t u => delay193_anti hp (le_add_of_nonneg_left u.1))
    rw [integral_const,smul_eq_mul,Measure.real,Measure.restrict_apply_univ,
      ←Measure.real,Real.volume_real_Icc,sub_zero,max_eq_left hr] at p
    apply Real.sqrt_le_iff.mpr
    refine ⟨mul_nonneg ap (delay193_pos hp).le,(mul_le_mul_iff_right₀ np).mp (p.trans ?_)⟩
    rw [mul_pow,mul_left_comm (n:ℝ)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right le (sq_nonneg _)) (sq_nonneg _)
  · have cd (r : ℝ) : IntegrableOn (fun t => delay193 t^2) (Icc 0 r) := by
      simpa using ((delay193_on (R:=r) (le_refl 0)).pow 2).integrableOn_compact isCompact_Icc
    have p := cmp delay193 (cd R) (fun t u => delay193_anti u.1 (le_add_of_nonneg_right hp))
    have sub : Icc (0:ℝ) R ⊆ Icc 0 (n:ℝ) := Icc_subset_Icc le_rfl le
    have v := setIntegral_mono_set (cd n) (ae_of_all _ fun t => sq_nonneg (delay193 t))
      (ae_of_all _ fun _ => @sub _)
    unfold oldFactor193
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (div_nonneg (integral_nonneg fun _ => sq_nonneg _) np.le),
      ←mul_div_assoc,le_div_iff₀ np,mul_comm]
    exact p.trans (mul_le_mul_of_nonneg_left v (sq_nonneg _))

end
end SlabHeat3D.EulerSum
