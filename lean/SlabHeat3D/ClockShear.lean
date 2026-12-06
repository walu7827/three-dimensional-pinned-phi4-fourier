import SlabHeat3D.MiddleCross
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open Measure
abbrev FiveTimes := ℝ × ℝ × ℝ × ℝ × ℝ

variable {A : Type} [MeasureSpace A] [SFinite (volume : Measure A)]

theorem clock_shift (f : A → ℝ) (m : Measurable f) :
    MeasurePreserving (fun p : ℝ × A => (f p.2+p.1,p.2)) := by
  have h := (MeasurePreserving.id (volume : Measure A)).skew_product
    (μc := (volume : Measure ℝ)) (μd := volume) (g := fun a t => f a+t)
    ((m.comp measurable_fst).add measurable_snd)
    (ae_of_all _ fun a => (measurePreserving_add_left volume (f a)).map_eq)
  exact measurePreserving_swap.comp (h.comp measurePreserving_swap)

theorem clock_reflect (f : A → ℝ) (m : Measurable f) :
    MeasurePreserving (fun p : ℝ × A => (f p.2-p.1,p.2)) := by
  simp only [sub_eq_add_neg]
  exact (clock_shift f m).comp ((Measure.measurePreserving_neg volume).prod (MeasurePreserving.id volume))

theorem clock_swap :
    MeasurePreserving (fun p : ℝ × ℝ × A => (p.2.1,p.1,p.2.2)) := by
  have h := measurePreserving_prodAssoc (volume : Measure ℝ) (volume : Measure ℝ) (volume : Measure A)
  exact h.comp ((measurePreserving_swap.prod (MeasurePreserving.id volume)).comp
    (h.symm MeasurableEquiv.prodAssoc))

theorem clock_third :
    MeasurePreserving (fun p : ℝ × ℝ × ℝ × A => (p.2.2.1,p.1,p.2.1,p.2.2.2)) :=
  clock_swap.comp ((MeasurePreserving.id volume).prod clock_swap)

theorem clock_fourth :
    MeasurePreserving (fun p : ℝ × ℝ × ℝ × ℝ × A =>
      (p.2.2.2.1,p.1,p.2.1,p.2.2.1,p.2.2.2.2)) :=
  clock_swap.comp ((MeasurePreserving.id volume).prod clock_third)

theorem clock_last :
    MeasurePreserving (fun p : FiveTimes =>
      (p.2.2.2.2,p.1,p.2.2.1,p.2.1,p.2.2.2.1)) := by
  have idr := MeasurePreserving.id (volume : Measure ℝ)
  have s := idr.prod (idr.prod (idr.prod (measurePreserving_swap
    (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)))))
  exact (idr.prod (idr.prod clock_swap)).comp (clock_fourth.comp s)


end
end SlabHeat3D
