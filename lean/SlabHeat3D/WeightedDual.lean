import SlabHeat3D.WindowPairing
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory

variable {E : Type*} [MeasurableSpace E] {μ : Measure E} [SFinite μ]

/-- Test the integrated field against itself. The finite-window envelope
justifies Fubini and disappears from the resulting constant. -/
theorem weighted_dual {F : ℝ → E → ℝ} (hm : Measurable (Function.uncurry F))
    {T : ℝ≥0} {B : E → ℝ} (hB : MemLp B 2 μ)
    (h : ∀ t ∈ Icc (0:ℝ) T, ∀ x, ‖F t x‖≤B x)
    {D : ℝ} (hd : 0≤D) (trace : ∀ f : E → ℝ, MemLp f 2 μ →
      Continuous (fun t => ∫ x, F t x*f x ∂μ) ∧
      (∫ t in (0:ℝ)..(T:ℝ), (∫ x, F t x*f x ∂μ)^2) ≤ D*(∫ x, f x^2 ∂μ))
    {s : Set ℝ} (sub : s ⊆ Ioc (0:ℝ) T) {w : ℝ → ℝ} (hw : MemLp w 2 (volume.restrict s)) :
    let H := fun x => ∫ t in s, w t*F t x
    MemLp H 2 μ ∧ (∫ x, H x^2 ∂μ) ≤ D*(∫ t in s, w t^2) := by
  intro H
  have a := Measure.restrict_mono (μ:=volume) sub le_rfl
  letI : IsFiniteMeasure (volume.restrict s) := isFiniteMeasure_of_le _ a
  have b : ∀ᵐ t ∂volume.restrict s, ∀ x, ‖F t x‖≤B x :=
    ae_mono a ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => h t (Ioc_subset_Icc_self ht))
  have i := hw.integrable (by norm_num)
  have j : MemLp H 2 μ := window_l2 hm hB b i
  refine ⟨j,?_⟩
  let c := fun t => ∫ x, F t x*H x ∂μ
  obtain ⟨hc,hc'⟩ := trace H j
  have l : MemLp c 2 (volume.restrict (Ioc (0:ℝ) T)) :=
    (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
      ((hc.pow 2).intervalIntegrable (μ:=volume) 0 (T:ℝ)).1
  have k : (∫ t in s, c t^2) ≤ D*(∫ x, H x^2 ∂μ) := by
    rw [intervalIntegral.integral_of_le T.coe_nonneg] at hc'
    exact (integral_mono_measure a (ae_of_all _ fun t => sq_nonneg (c t)) l.integrable_sq).trans hc'
  have e : (∫ x, H x^2 ∂μ)=∫ t in s, w t*c t := by
    simp_rw [fun x => sq (H x)]
    exact window_pairing hm hB b i j
  have m := (real_pair_square hw (l.mono_measure a)).trans
    (mul_le_mul_of_nonneg_left k (integral_nonneg fun _ => sq_nonneg _))
  rw [←e,sq] at m
  have e0 : 0≤∫ x, H x^2 ∂μ := integral_nonneg fun x => sq_nonneg (H x)
  rcases e0.eq_or_lt with z|z
  · rw [←z]; exact mul_nonneg hd (integral_nonneg fun _ => sq_nonneg _)
  · apply le_of_mul_le_mul_right _ z
    linarith


end
end SlabHeat3D
