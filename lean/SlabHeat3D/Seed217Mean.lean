import SlabHeat3D.Marks215Tower
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

/-- The remaining average in (217), with the full macroscopic time window. -/
def mean217 (B : ℝ) (n : ℕ) :=
  (n:ℝ)⁻¹*(∫ t in Icc (0:ℝ) ((n:ℝ)*B),delay193 t)

theorem mean_zero217 {B : ℝ} (hb : 0<B) : Tendsto (mean217 B) atTop (𝓝 0) := by
  let f := fun (n : ℕ) (t : ℝ) => delay193 (n*t)
  let m := volume.restrict (Ioc (0:ℝ) B)
  have h : Tendsto (fun n => ∫ t,f n t ∂m) atTop (𝓝 (∫ _t,(0:ℝ) ∂m)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => 1) _ (integrable_const _)
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have p := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) ht.1.le
      rw [Real.norm_eq_abs,abs_of_pos (delay193_pos p)]
      simpa [delay193] using delay193_anti (le_refl 0) p
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact delay193_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const ht.1)
    · intro n
      have c : ContinuousOn (f n) (Ioc (0:ℝ) B) := by
        unfold f delay193
        apply (continuous_const.add (continuous_const.mul continuous_id)).continuousOn.rpow continuousOn_const
        intro t ht
        exact Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one
          (mul_nonneg (Nat.cast_nonneg n) ht.1.le)))
      exact c.aestronglyMeasurable measurableSet_Ioc
  simp only [integral_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have p : 0<(n:ℝ) := by positivity
  unfold mean217 m f
  rw [←intervalIntegral.integral_of_le hb.le,
    intervalIntegral.integral_comp_mul_left delay193 p.ne',mul_zero,
    intervalIntegral.integral_of_le (mul_nonneg p.le hb.le),integral_Icc_eq_integral_Ioc,smul_eq_mul]

theorem mean_le217 {n : ℕ} {B r h : ℝ} (hr : r ∈ Icc (0:ℝ) B) (hp : 0≤h) :
    (∫ t in Icc (0:ℝ) ((n:ℝ)*r),delay193 (t+h))≤
      ∫ t in Icc (0:ℝ) ((n:ℝ)*B),delay193 t := by
  have i (R : ℝ) : IntegrableOn delay193 (Icc (0:ℝ) R) := by
    simpa using (delay193_on (R:=R) (le_refl 0)).integrableOn_compact isCompact_Icc
  have sub : Icc (0:ℝ) ((n:ℝ)*r) ⊆ Icc 0 ((n:ℝ)*B) :=
    Icc_subset_Icc le_rfl (mul_le_mul_of_nonneg_left hr.2 (Nat.cast_nonneg _))
  refine (setIntegral_mono_on ((delay193_on hp).integrableOn_compact isCompact_Icc)
    (i _) measurableSet_Icc (fun t ht => delay193_anti ht.1 (le_add_of_nonneg_right hp))).trans ?_
  apply setIntegral_mono_set (i _) _ (ae_of_all _ fun _ => @sub _)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact (delay193_pos ht.1).le

end
end SlabHeat3D.EulerSum
