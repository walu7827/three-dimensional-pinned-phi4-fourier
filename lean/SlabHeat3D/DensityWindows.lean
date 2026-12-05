import SlabHeat3D.LongDecayMass
namespace SlabHeat3D
open Finset MeasureTheory Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Interval Topology NNReal ComplexConjugate
open Filter
variable {T u : ℝ}
local notation "μ₀" => volume.restrict (Icc (0:ℝ) T)

theorem density_localize {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set ℝ} (ms : MeasurableSet s) (sub : s ⊆ Icc 0 T)
    (w : ℝ → ℂ) (f : ℝ → ℂ → E) (z : ∀ t,f t 0=0) :
    (∫ t,f t (s.indicator w t) ∂μ₀)=∫ t in s,f t (w t) := by
  have e (t) : f t (s.indicator w t)=s.indicator (fun x => f x (w x)) t := by
    by_cases h : t ∈ s <;> simp [Set.indicator,h,z]
  simp_rw [e]
  rw [integral_indicator ms,Measure.restrict_restrict ms,inter_eq_self_of_subset_left sub]

theorem localized_size {s : Set ℝ} (ms : MeasurableSet s) (sub : s ⊆ Icc 0 T)
    (w : ℝ → ℂ) :
    timeSize T (s.indicator w)=Real.sqrt (∫ t in s,‖w t‖^2) := by
  unfold timeSize
  rw [density_localize ms sub w (fun _ z => ‖z‖^2) (by simp)]

theorem long_mark_cost {n : ℕ} (hn : 0<n) (le : densityCut n≤T)
    {w : ℝ → ℂ} (hw : MemLp w 2 μ₀) :
    markIntegral T ((Icc (densityCut n) T).indicator w)≤
      timeSize T ((Icc (densityCut n) T).indicator w)/Real.sqrt n := by
  have sub := Icc_subset_Icc_left (b:=T) (density_cut_pos hn).le
  let m := (volume : Measure ℝ).restrict (Icc (densityCut n) T)
  have d : ContinuousOn markDecay (Icc (densityCut n) T) := (mark_decay_cont T).mono sub
  have a : MemLp markDecay 2 m :=
    (memLp_two_iff_integrable_sq (d.aestronglyMeasurable measurableSet_Icc)).mpr
      ((d.pow 2).integrableOn_compact isCompact_Icc)
  have b : MemLp w 2 m := hw.mono_measure (Measure.restrict_mono sub le_rfl)
  unfold markIntegral
  rw [density_localize measurableSet_Icc sub w (fun t z => ‖z‖*markDecay t) (by simp),
    localized_size measurableSet_Icc sub]
  have p : ∀ᵐ t ∂m,0≤markDecay t :=
    (ae_restrict_mem measurableSet_Icc).mono fun _ ht => (mark_decay_pos (sub ht).1).le
  apply (density_cauchy b.norm a (ae_of_all _ fun _ => norm_nonneg _) p).trans
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (long_decay_scale hn le) (Real.sqrt_nonneg _)

theorem continuous_density_mem {j : ℝ → ℂ} (c : Continuous j) : MemLp j 2 μ₀ :=
  (memLp_two_iff_integrable_sq_norm c.aestronglyMeasurable).mpr
    ((c.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc)

end
end SlabHeat3D
