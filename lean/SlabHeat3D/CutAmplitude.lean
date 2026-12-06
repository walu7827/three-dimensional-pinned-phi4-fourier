import SlabHeat3D.SquareCutoff
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Filter Set

structure PatchAmplitude (b : Control) (δ : ℝ) (u : Control) (A : ℝ)
    (a : Direction → ℂ) : Prop where
  smooth : ContDiff ℝ 1 a
  compact : HasCompactSupport a
  near : ∀ x ∈ tsupport a, dist (u,x) (b,0)<δ
  size : ∀ x ∈ tsupport a, ‖a x‖≤A
  slope : ∀ x ∈ tsupport a, ∀ d, coordinate d → ‖fderiv ℝ a x d‖≤A

def outsideCut (o : Direction) (R : ℝ) (a : Direction → ℂ) :=
  fun x => a x*(1-cut o R x)

def insideCut (o : Direction) (R : ℝ) (a : Direction → ℂ) :=
  fun x => a x*cut o R x

variable {f : PlanePoint → ℝ} {s t A δ R : ℝ} {u b : Control} {c : Control → Direction}
  {a : Direction → ℂ}

theorem outside_amplitude {B : ℝ} (hb : 0<B)
    (slope : ∀ (o : Direction) (R : ℝ), 0<R → ∀ x d : Direction, coordinate d →
      ‖x-o‖*‖fderiv ℝ (cut o R) x d‖≤B)
    (ha : PatchAmplitude b δ u A a) (hA : 0≤A)
    (localSize : ∀ x ∈ tsupport a, ‖x-c u‖≤1)
    (hr : 0<R) (ht : coreRadius t≤R) (hh : 4*|meanCurv f s (u,c u)|≤R) :
    OuterAmplitude f s c b δ u t ((1+B)*A) (outsideCut (c u) R a) := by
  have sub : tsupport (outsideCut (c u) R a) ⊆ tsupport a := tsupport_mul_subset_left
  have far (x) (hx : x ∈ tsupport (outsideCut (c u) R a)) : R≤‖x-c u‖ :=
    (cut_support (c u) hr).2 (tsupport_mul_subset_right hx)
  have smooth : ContDiff ℝ 1 (fun x => 1-cut (c u) R x) :=
    contDiff_const.sub (cut_smooth _ _ 1)
  refine ⟨ha.smooth.mul smooth,ha.compact.mul_right,fun x hx => ha.near x (sub hx),
    fun x hx => ⟨ht.trans (far x hx),hh.trans (far x hx)⟩,?_,?_⟩
  · intro x hx
    rw [outsideCut,norm_mul]
    have e := mul_le_mul (ha.size x (sub hx)) (cut_bounds (c u) hr x).2.1 (norm_nonneg _) hA
    nlinarith only [e,mul_nonneg hb.le hA]
  · intro x hx d hd
    have g := ((cut_smooth (c u) R 1).differentiable one_ne_zero x).hasFDerivAt
    have e := (ha.smooth.differentiable one_ne_zero x).hasFDerivAt.mul (g.const_sub 1)
    unfold outsideCut
    erw [e.fderiv]
    rw [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.neg_apply,smul_eq_mul,smul_eq_mul]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,norm_neg,le_div_iff₀ (hr.trans_le (far x hx))]
    have l := mul_le_mul_of_nonneg_left (slope (c u) R hr x d hd) hA
    have m := mul_le_mul_of_nonneg_right (ha.size x (sub hx))
      (mul_nonneg (norm_nonneg (x-c u)) (norm_nonneg (fderiv ℝ (cut (c u) R) x d)))
    have n := mul_le_mul (cut_bounds (c u) hr x).2.1 (ha.slope x (sub hx) d hd)
      (norm_nonneg _) zero_le_one
    have p := mul_le_mul n (localSize x (sub hx)) (norm_nonneg _) (by positivity)
    linarith only [l,m,p]

theorem inside_size (o : Direction) (hr : 0<R) (ha : PatchAmplitude b δ u A a) (hA : 0≤A)
    (g : Direction → ℂ) (unit : ∀ x, ‖g x‖=1) :
    ‖∫ x, insideCut o R a x*g x‖≤A*(4*R)^2 := by
  have zero (x) (hx : x ∉ Metric.closedBall o (2*R)) : insideCut o R a x*g x=0 := by
    rw [Metric.mem_closedBall,dist_eq_norm,not_le] at hx
    simp [insideCut,(cut_bounds o hr x).2.2.2 hx.le]
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero zero]
  have vol := square_volume o (by positivity : 0≤2*R)
  have fin : volume (Metric.closedBall o (2*R))<⊤ := vol.trans_lt ENNReal.ofReal_lt_top
  have bound (x) (_ : x ∈ Metric.closedBall o (2*R)) : ‖insideCut o R a x*g x‖≤A := by
    rw [insideCut,norm_mul,unit,mul_one,norm_mul]
    by_cases h : x ∈ tsupport a
    · exact (mul_le_mul (ha.size x h) (cut_bounds o hr x).1 (norm_nonneg _) hA).trans
        (le_of_eq (mul_one _))
    · simpa [image_eq_zero_of_notMem_tsupport h] using hA
  apply (norm_setIntegral_le_of_norm_le_const fin bound).trans
  rw [measureReal_def,vol,ENNReal.toReal_ofReal (sq_nonneg _)]
  exact le_of_eq (by ring)

theorem cut_integral (o : Direction) (R : ℝ) (ha : PatchAmplitude b δ u A a)
    {g : Direction → ℂ} (hg : ∀ x ∈ tsupport a, ContDiffAt ℝ 1 g x) :
    (∫ x, a x*g x)-(∫ x, insideCut o R a x*g x)=∫ x, outsideCut o R a x*g x := by
  have i := (smooth_product ha.smooth hg).continuous.integrable_of_hasCompactSupport
    (μ := volume) (ha.compact.mul_right (f' := g))
  have k : ContDiff ℝ 1 (insideCut o R a) := ha.smooth.mul (cut_smooth _ _ 1)
  have j := (smooth_product k (fun x hx => hg x (tsupport_mul_subset_left hx))).continuous
    |>.integrable_of_hasCompactSupport (μ := volume)
      (show HasCompactSupport (fun x => insideCut o R a x*g x) from
        (ha.compact.mul_right (f' := cut o R)).mul_right)
  rw [←integral_sub i j]
  congr 1
  funext x
  unfold insideCut outsideCut
  ring

end Dispersion

end
end SlabHeat3D
