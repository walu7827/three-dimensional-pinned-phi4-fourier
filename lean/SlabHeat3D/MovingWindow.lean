import SlabHeat3D.SlabCross
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open Set
variable {Ω : Type*} [MeasurableSpace Ω]

theorem measurable_slice {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) [SFinite μ]
    {f : Ω → Z → ℂ} (h : Measurable (Function.uncurry f)) :
    Measurable fun p => ∫ t, f p t ∂μ :=
  (StronglyMeasurable.integral_prod_right (f := f) (ν := μ) h.stronglyMeasurable).measurable

theorem measurable_moving {a b : Ω → ℝ} (ha : Measurable a) (hb : Measurable b)
    {f : Ω → ℝ → ℂ} (h : Measurable (Function.uncurry f)) :
    Measurable fun p => ∫ t in a p..b p, f p t := by
  have aux (u v : Ω → ℝ) (hu : Measurable u) (hv : Measurable v) :
      Measurable fun p => ∫ t in Ioc (u p) (v p), f p t := by
    simp_rw [← integral_indicator measurableSet_Ioc]
    apply measurable_slice
    let S := {p : Ω × ℝ | u p.1 < p.2 ∧ p.2 ≤ v p.1}
    have m : MeasurableSet S :=
      (measurableSet_lt (hu.comp measurable_fst) measurable_snd).inter
        (measurableSet_le measurable_snd (hv.comp measurable_fst))
    convert h.indicator m using 1
  exact (aux a b ha hb).sub (aux b a hb ha)

theorem interval_control {a b : ℝ} (hab : a≤b) {f : ℝ → ℂ} {g : ℝ → ℝ}
    (m : Measurable f) (c : Continuous g) (bound : ∀ t ∈ Icc a b, ‖f t‖≤g t) :
    IntervalIntegrable f volume a b ∧ ‖∫ t in a..b, f t‖ ≤ ∫ t in a..b, g t := by
  have i := c.intervalIntegrable a b (μ := volume)
  refine ⟨i.mono_fun' m.aestronglyMeasurable ?_,
    intervalIntegral.norm_integral_le_of_norm_le hab
      (Filter.Eventually.of_forall fun t ht => bound t ⟨ht.1.le,ht.2⟩) i⟩
  rw [uIoc_of_le hab]
  exact (ae_restrict_mem measurableSet_Ioc).mono fun t ht => bound t ⟨ht.1.le,ht.2⟩


end
end SlabHeat3D
