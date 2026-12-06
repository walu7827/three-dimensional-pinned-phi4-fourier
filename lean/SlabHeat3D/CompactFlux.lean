import SlabHeat3D.OuterSummation
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Filter Set

def partialFlux (g : Direction → ℂ) (d x : Direction) := fderiv ℝ g x d

theorem compact_derivative (g : Direction → ℂ) (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport g) (d : Direction) :
    Integrable (partialFlux g d) ∧ (∫ x, partialFlux g d x)=0 := by
  have k : HasCompactSupport (partialFlux g d) :=
    (hc.fderiv ℝ).comp_left (g := fun L : Direction →L[ℝ] ℂ => L d) rfl
  have l : Continuous (partialFlux g d) :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have i := l.integrable_of_hasCompactSupport (μ := volume) k
  have j := hg.continuous.integrable_of_hasCompactSupport (μ := volume) hc
  have e := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ => (1:ℂ)) (g := g) (v := d) (by simp)
    (by simpa [partialFlux] using i) (by simpa using j)
    (fun _ _ => differentiableAt_const _) (fun x _ => hg.differentiable one_ne_zero x)
  exact ⟨i,by simpa [partialFlux] using e⟩

/-- Coefficients may be smooth only near the amplitude support. Extending
the product by its actual zero values creates no artificial boundary. -/
theorem smooth_product {a b : Direction → ℂ} (ha : ContDiff ℝ 1 a)
    (hb : ∀ x ∈ tsupport a, ContDiffAt ℝ 1 b x) :
    ContDiff ℝ 1 (fun x => a x*b x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases h : x ∈ tsupport a
  · exact ha.contDiffAt.mul (hb x h)
  apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with y hy
  change a y=0 at hy
  simp [hy]

def corrected (g F H : Direction → ℂ) (x : Direction) :=
  g x-partialFlux F ex x-partialFlux H ey x

theorem compact_identity {a b F H : Direction → ℂ}
    (ha : ContDiff ℝ 1 a) (hc : HasCompactSupport a)
    (hb : ∀ x ∈ tsupport a, ContDiffAt ℝ 1 b x)
    (hf : ∀ x ∈ tsupport a, ContDiffAt ℝ 1 F x)
    (hh : ∀ x ∈ tsupport a, ContDiffAt ℝ 1 H x) :
    (∫ x, a x*b x)=∫ x in tsupport a, corrected (a*b) (a*F) (a*H) x := by
  have g := (smooth_product ha hb).continuous.integrable_of_hasCompactSupport
    (μ := volume) (hc.mul_right (f' := b))
  obtain ⟨i,l⟩ := compact_derivative (a*F) (smooth_product ha hf) hc.mul_right ex
  obtain ⟨j,r⟩ := compact_derivative (a*H) (smooth_product ha hh) hc.mul_right ey
  have zero (x) (hx : x ∉ tsupport a) : corrected (a*b) (a*F) (a*H) x=0 := by
    have e : x ∉ tsupport (a*F) := fun k => hx (tsupport_mul_subset_left k)
    have f : x ∉ tsupport (a*H) := fun k => hx (tsupport_mul_subset_left k)
    simp [corrected,partialFlux,image_eq_zero_of_notMem_tsupport hx,
      fderiv_of_notMem_tsupport ℝ e,fderiv_of_notMem_tsupport ℝ f]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero zero]
  change (∫ x, (a*b) x)=∫ x, (a*b) x-partialFlux (a*F) ex x-partialFlux (a*H) ey x
  have t := integral_sub (g.sub i) j
  simp only [Pi.sub_apply,integral_sub g i,l,r,sub_zero] at t
  exact t.symm

end Dispersion

end
end SlabHeat3D
