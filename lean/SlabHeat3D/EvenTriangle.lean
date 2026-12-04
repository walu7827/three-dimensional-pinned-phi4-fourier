import SlabHeat3D.BubbleScale
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open Set

def upperIntegral (L : ℝ) (F : ℝ → ℝ → ℝ) := ∫ x in -L..L, ∫ y in x..L, F x y

theorem upper_continuous (L : ℝ) {F : ℝ → ℝ → ℝ} (h : Continuous (Function.uncurry F)) :
    Continuous (fun x => ∫ y in x..L, F x y) := by
  have c : Continuous (fun x => ∫ y in L..x, F x y) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous h continuous_id
  simp_rw [intervalIntegral.integral_symm L]
  exact c.neg

theorem reflect_triangle (L : ℝ) {F : ℝ → ℝ → ℝ} (h : Continuous (Function.uncurry F))
    (even : ∀ x y, F (-x) (-y)=F x y) :
    2*upperIntegral L F=∫ x in -L..L, ∫ y in -L..L, F x y := by
  let G := fun x => ∫ y in x..L, F x y
  have c : Continuous G := upper_continuous L h
  have rev : (∫ x in -L..L, G (-x))=∫ x in -L..L, G x := by
    rw [intervalIntegral.integral_comp_neg,neg_neg]
  change 2*(∫ x in -L..L, G x)=_
  rw [two_mul]
  calc
    _ = (∫ x in -L..L, G (-x))+(∫ x in -L..L, G x) := by rw [rev]
    _ = _ := by
      rw [←intervalIntegral.integral_add ((show Continuous (fun x => G (-x)) from c.comp continuous_neg).intervalIntegrable _ _)
        (c.intervalIntegrable _ _)]
      apply intervalIntegral.integral_congr
      intro x _
      change G (-x)+G x=_
      have d : Continuous (F x) := h.comp (continuous_const.prodMk continuous_id)
      have e : G (-x)=∫ y in -L..x, F x y := by
        have v := intervalIntegral.integral_comp_neg (a := -L) (b := x) (F (-x))
        rw [neg_neg] at v
        simp only [even] at v
        exact v.symm
      rw [e]
      exact intervalIntegral.integral_add_adjacent_intervals (d.intervalIntegrable _ _) (d.intervalIntegrable _ _)

theorem abs_interval {L : ℝ} (hl : 0≤L) {f : ℝ → ℝ} (c : Continuous f) :
    (∫ x in -L..L, f |x|)=2*(∫ x in (0:ℝ)..L, f x) := by
  let g := fun x : ℝ => f |x|
  have d : Continuous g := c.comp continuous_abs
  have a : (∫ x in (0:ℝ)..L, g x)=∫ x in (0:ℝ)..L, f x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hl] at hx
    exact congrArg f (abs_of_nonneg hx.1)
  have b := intervalIntegral.integral_comp_neg (a := 0) (b := L) g
  rw [neg_zero] at b
  simp only [g,abs_neg] at b
  change (∫ x in (0:ℝ)..L, g x)=∫ x in -L..0, g x at b
  change (∫ x in -L..L, g x)=_
  rw [←intervalIntegral.integral_add_adjacent_intervals (d.intervalIntegrable (-L) 0)
    (d.intervalIntegrable _ _),←b,a,two_mul]

end
end SlabHeat3D
