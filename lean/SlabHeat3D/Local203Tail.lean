import SlabHeat3D.Local203Clock
namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

variable {n M : ℕ} [NeZero M] {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)

variable {f : ℝ → ℝ}

def tail203 (f : ℝ → ℝ) (n : ℕ) (R η : ℝ) :=
  ∫ t in Ioi (0:ℝ),f t*cost203 n R η t

theorem majorant203 (i : IntegrableOn f (Ioi 0)) (q : ∀ t,0<t → 0≤f t)
    (n : ℕ) (R η : ℝ) :
    IntegrableOn (fun t => f t*cost203 n R η t) (Ioi 0) ∧
    (∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),‖f t*cost203 n R η t‖≤f t*2) := by
  have b : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),‖f t*cost203 n R η t‖≤f t*2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have h := q t ht
    have e := cost_bound203 (n:=n) R η (le_of_lt ht)
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg h e.1)]
    exact mul_le_mul_of_nonneg_left e.2 h
  exact ⟨(i.mul_const 2).mono' (i.aestronglyMeasurable.mul (cost_meas203 R η).aestronglyMeasurable) b,b⟩

theorem tail_bound203 (i : IntegrableOn f (Ioi 0)) (q : ∀ t,0<t → 0≤f t)
    (n : ℕ) (R η : ℝ) :
    0≤tail203 f n R η ∧ tail203 f n R η≤(∫ t in Ioi (0:ℝ),f t)*2 := by
  have h := majorant203 i q n R η
  constructor
  · apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (q t ht) (cost_bound203 _ _ (le_of_lt ht)).1
  · rw [←integral_mul_const]
    exact integral_mono_ae h.1 (i.mul_const 2) (h.2.mono fun _ v => (le_abs_self _).trans v)

/-- Fixed time first, then remove the tail with the integrable bound
of R22 §5. Only that scalar bound is integrated on the half-line. -/
theorem tail_limit203 (i : IntegrableOn f (Ioi 0)) (q : ∀ t,0<t → 0≤f t)
    (B η : ℝ) (j : ℕ) :
    Tendsto (fun n => tail203 f n (growingWindows B n (j+1)) η) atTop (𝓝 0) := by
  have h n := majorant203 i q n (growingWindows B n (j+1)) η
  have u := tendsto_integral_filter_of_dominated_convergence
    (f:=fun _ => (0:ℝ)) (F:=fun n t => f t*cost203 n (growingWindows B n (j+1)) η t)
    (fun t => f t*2) (Eventually.of_forall fun n => (h n).1.aestronglyMeasurable)
    (Eventually.of_forall fun n => (h n).2) (i.mul_const 2)
    (ae_of_all _ fun t => by simpa using (cost_limit203 B η t j).const_mul (f t))
  simpa only [integral_zero] using u

end
end SlabHeat3D.EulerSum
