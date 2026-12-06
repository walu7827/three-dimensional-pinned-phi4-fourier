import SlabHeat3D.OscillationScale
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Set

theorem closed_rectangle_fubini {a b c d : ℝ} (hab : a≤b) (hcd : c≤d)
    {w : ℝ → ℝ → ℂ} (hw : ContinuousOn (Function.uncurry w) (Icc a b ×ˢ Icc c d)) :
    IntervalIntegrable (fun x => ∫ y in c..d, w x y) volume a b ∧
    (∫ x in a..b, ∫ y in c..d, w x y)=∫ y in c..d, ∫ x in a..b, w x y := by
  have k : Integrable (Function.uncurry w)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) := by
    rw [Measure.prod_restrict]
    exact ((hw.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self))
  simp only [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hcd,
    intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact ⟨k.integral_prod_left,integral_integral_swap k⟩

/-- Joint continuity is only needed on the integration rectangle. The
second budget controls the x variation of the y derivative. -/
structure RectangleAmplitude (a b c d A B : ℝ) (w W : ℝ → ℝ → ℂ) : Prop where
  vertical : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, HasDerivAt (w x) (W x y) y
  joint : ContinuousOn (Function.uncurry W) (Icc a b ×ˢ Icc c d)
  top : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 (fun z => w z d) x
  horizontal : ∀ y ∈ Icc c d, ∀ x ∈ Icc a b, ContDiffAt ℝ 1 (fun z => W z y) x
  top_cost : lineBudget a b (fun z => w z d)≤A
  mixed_cost : ∀ y ∈ Icc c d, lineBudget a b (fun z => W z y)≤B

def rectangleOsc (a b c d t : ℝ) (f g : ℝ → ℝ) (w : ℝ → ℝ → ℂ) :=
  ∫ x in a..b, osc t f x*(∫ y in c..d, osc t g y*w x y)

theorem rectangle_identity {a b c d t A B : ℝ} {f g : ℝ → ℝ} {w W : ℝ → ℝ → ℂ}
    (hab : a≤b) (hcd : c≤d) (hf : ∀ x ∈ Icc a b, ContDiffAt ℝ ⊤ f x)
    (hg : ∀ y ∈ Icc c d, ContDiffAt ℝ ⊤ g y) (h : RectangleAmplitude a b c d A B w W) :
    let P := fun y => ∫ z in c..y, osc t g z
    rectangleOsc a b c d t f g w=
      (∫ x in a..b, osc t f x*w x d)*P d-
      ∫ y in c..d, (∫ x in a..b, osc t f x*W x y)*P y := by
  intro P
  have p (y) (hy : y ∈ Icc c d) : HasDerivAt P (osc t g y) y := osc_primitive_deriv hg t hy
  have cp : ContinuousOn P (Icc c d) := fun y hy => (p y hy).continuousAt.continuousWithinAt
  have cf := osc_cont hf t
  let R := fun x y => osc t f x*W x y*P y
  have cr : ContinuousOn (Function.uncurry R) (Icc a b ×ˢ Icc c d) :=
    ((cf.comp continuous_fst.continuousOn (fun _ h => h.1)).mul h.joint).mul
      (cp.comp continuous_snd.continuousOn (fun _ h => h.2))
  obtain ⟨int,swap⟩ := closed_rectangle_fubini hab hcd cr
  have edge : IntervalIntegrable (fun x => osc t f x*w x d*P d) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact (cf.mul (fun x hx => (h.top x hx).continuousAt.continuousWithinAt)).mul continuousOn_const
  have eq : EqOn (fun x => osc t f x*(∫ y in c..d, osc t g y*w x y))
      (fun x => osc t f x*w x d*P d-(∫ y in c..d, R x y)) [[a,b]] := by
    rw [uIcc_of_le hab]
    intro x hx
    have cw : ContinuousOn (W x) (Icc c d) :=
      h.joint.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hy => ⟨hx,hy⟩)
    have e := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := c) (b := d)
      (u := w x) (u' := W x) (v := P) (v' := osc t g)
      (by rw [uIcc_of_le hcd]; exact h.vertical x hx) (by rwa [uIcc_of_le hcd])
      (by apply ContinuousOn.intervalIntegrable; rwa [uIcc_of_le hcd])
      (by apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hcd]; exact osc_cont hg t)
    rw [show P c=0 from intervalIntegral.integral_same,mul_zero,sub_zero] at e
    have flip : (fun y => osc t g y*w x y)=fun y => w x y*osc t g y := funext (fun _ => mul_comm _ _)
    dsimp only
    rw [flip,e,mul_sub,←mul_assoc,←intervalIntegral.integral_const_mul]
    simp only [R,mul_assoc,intervalIntegral.integral_const_mul]
  unfold rectangleOsc
  rw [intervalIntegral.integral_congr eq,intervalIntegral.integral_sub edge int,swap,
    intervalIntegral.integral_mul_const]
  simp only [R,intervalIntegral.integral_mul_const]

end Dispersion

end
end SlabHeat3D
