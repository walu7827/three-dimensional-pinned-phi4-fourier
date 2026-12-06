import SlabHeat3D.GridTesting
namespace SlabHeat3D
open Finset Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

open ProbabilityTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory

variable {E : Type*} [MeasurableSpace E] {μ : Measure E} {m : Measure ℝ}

theorem real_l2_square {f : E → ℝ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖^2=∫ x, f x^2 ∂μ := by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]

theorem real_pair_square {f g : E → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, f x*g x ∂μ)^2 ≤ (∫ x, f x^2 ∂μ)*(∫ x, g x^2 ∂μ) := by
  have e : ⟪hg.toLp g,hf.toLp f⟫_ℝ=∫ x, f x*g x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x hx hy
    rw [hx,hy]
    rfl
  rw [←e,sq,←real_l2_square hf,←real_l2_square hg,mul_comm (‖hf.toLp f‖^2),
    ←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq]
  exact real_inner_mul_inner_self_le _ _

variable [SFinite μ] [SFinite m] {F : ℝ → E → ℝ} {B : E → ℝ} {w : ℝ → ℝ}
    (hm : Measurable (Function.uncurry F)) (hB : MemLp B 2 μ)
    (h : ∀ᵐ t ∂m, ∀ x, ‖F t x‖≤B x) (hw : Integrable w m)
include hm hB h hw

theorem window_pairing {f : E → ℝ} (hf : MemLp f 2 μ) :
    (∫ x, (∫ t, w t*F t x ∂m)*f x ∂μ)=
      ∫ t, w t*(∫ x, F t x*f x ∂μ) ∂m := by
  let k := fun t x => w t*(F t x*f x)
  have i : Integrable (Function.uncurry k) (m.prod μ) := by
    have a := hw.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst (ν:=μ))
    have b := hf.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd (μ:=m))
    refine (hw.norm.mul_prod (hB.integrable_mul hf.norm)).mono'
      (a.mul (hm.aestronglyMeasurable.mul b)) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h] with p hp
    change ‖w p.1*(F p.1 p.2*f p.2)‖ ≤ ‖w p.1‖*(B p.2*‖f p.2‖)
    rw [norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hp p.2) (norm_nonneg _))
      (norm_nonneg _)
  simp_rw [←integral_mul_const,←integral_const_mul,mul_assoc]
  exact (integral_integral_swap (f:=k) i).symm

theorem window_l2 :
    MemLp (fun x => ∫ t, w t*F t x ∂m) 2 μ := by
  have a := hw.aestronglyMeasurable.comp_quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_fst (ν:=μ))
  have b : AEStronglyMeasurable (fun p : ℝ × E => w p.1*F p.1 p.2) (m.prod μ) :=
    a.mul hm.aestronglyMeasurable
  refine (hB.const_mul (∫ t, ‖w t‖ ∂m)).mono b.prod_swap.integral_prod_right' ?_
  filter_upwards with x
  have e := norm_integral_le_of_norm_le (f:=fun t => w t*F t x) (hw.norm.mul_const (B x))
    (h.mono fun t ht => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (ht x) (norm_nonneg _))
  rw [integral_mul_const] at e
  exact e.trans (le_abs_self _)


end
end SlabHeat3D
