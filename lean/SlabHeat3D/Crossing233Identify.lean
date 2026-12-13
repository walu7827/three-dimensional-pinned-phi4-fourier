import SlabHeat3D.Crossing233Compact
import Mathlib.MeasureTheory.Integral.DominatedConvergence
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
open scoped NNReal ENNReal Real Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8192

variable {u v : ℝ} {f g : ℝ → ℂ}

/-- Unit Laplace parameter in (227). The upper endpoint remains fixed. -/
def weight233 (t : ℝ) : ℂ := ↑(t*Real.exp (-t))

theorem continuous_weight233 : Continuous weight233 := by unfold weight233; fun_prop

private theorem diff233 (hf : ContinuousOn f (Icc u v)) {t : ℝ} (ht : t ∈ Ioo u v) :
    HasDerivAt (fun a => ∫ x in a..v,weight233 x*f x) (-(weight233 t*f t)) t := by
  have c := continuous_weight233.continuousOn.mul hf
  have m : Icc u v ∈ 𝓝 t := mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Icc_self
  refine intervalIntegral.integral_hasDerivAt_left ?_
    ((c.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
    (c.continuousAt m)
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le ht.2.le]
  exact c.mono (Icc_subset_Icc_left ht.1.le)

/-- R25 §3. For every interior time differentiate the moving lower
endpoint, then use continuity at both ends. -/
theorem identify233 (hu : 0<u) (hv : u<v) (hf : ContinuousOn f (Icc u v))
    (hg : ContinuousOn g (Icc u v))
    (e : ∀ a ∈ Ioo u v, (∫ t in a..v,weight233 t*f t)=∫ t in a..v,weight233 t*g t) :
    EqOn f g (Icc u v) := by
  suffices h : EqOn f g (Ioo u v) from
    h.of_subset_closure hf hg Ioo_subset_Icc_self (by rw [closure_Ioo hv.ne])
  intro t ht
  have h := (diff233 hf ht).congr_of_eventuallyEq
    (show (fun a => ∫ x in a..v,weight233 x*g x) =ᶠ[𝓝 t]
      (fun a => ∫ x in a..v,weight233 x*f x) from
      (isOpen_Ioo.eventually_mem ht).mono fun a ha => (e a ha).symm)
  have p := hu.trans ht.1
  have w : weight233 t ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  exact mul_left_cancel₀ w (neg_injective (h.unique (diff233 hg ht)))

theorem window_limit233 {F : ℕ → ℝ → ℝ} {a : ℝ} (ha : a ∈ Ioo u v)
    (b : ∀ n, ∀ t ∈ Icc u v, F n t ∈ Icc (0:ℝ) (1/2))
    (c : ∀ n, ContinuousOn (F n) (Icc u v))
    (h : ∀ t ∈ Icc u v, Tendsto (fun n => (F n t : ℂ)) atTop (𝓝 (f t))) :
    Tendsto (fun n => ∫ t in a..v, weight233 t*(F n t:ℂ)) atTop
      (𝓝 (∫ t in a..v, weight233 t*f t)) := by
  simp only [intervalIntegral.integral_of_le ha.2.le]
  have sub : Ioc a v ⊆ Icc u v := Ioc_subset_Icc_self.trans (Icc_subset_Icc_left ha.1.le)
  refine tendsto_integral_of_dominated_convergence (fun t => ‖weight233 t‖)
    (fun n => (continuous_weight233.continuousOn.mul
      (Complex.continuous_ofReal.comp_continuousOn ((c n).mono sub))).aestronglyMeasurable
        measurableSet_Ioc) (continuous_weight233.norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self) (fun n => ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have i := b n t (sub ht)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg i.1]
    exact mul_le_of_le_one_right (norm_nonneg _) (i.2.trans (by norm_num))
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (h t (sub ht)).const_mul _

end
end SlabHeat3D
