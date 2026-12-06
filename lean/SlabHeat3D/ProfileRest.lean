import SlabHeat3D.ProfilePullback
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Set

def profileRest (p : Direction → ℂ) (o : Direction) (R : ℝ) (a : Direction → ℂ) :=
  fun x => a x*(1-pullProfile p o R x)

variable {f : PlanePoint → ℝ} {s t A δ R : ℝ} {u b : Control} {c : Control → Direction}
  {a : Direction → ℂ}

theorem profile_rest_amplitude {p : Direction → ℂ} (hp : InnerProfile p)
    (one : ∀ x, ‖x‖≤1 → p x=1) {B : ℝ} (hb : 0<B)
    (slope : ∀ (o : Direction) (R : ℝ), 0<R → ∀ x d : Direction, coordinate d →
      ‖x-o‖*‖fderiv ℝ (pullProfile p o R) x d‖≤B)
    (ha : PatchAmplitude b δ u A a) (hA : 0≤A)
    (localSize : ∀ x ∈ tsupport a, ‖x-c u‖≤1)
    (hr : 0<R) (ht : coreRadius t≤R) (hh : 4*|meanCurv f s (u,c u)|≤R) :
    OuterAmplitude f s c b δ u t ((1+B)*A) (profileRest p (c u) R a) := by
  have sub : tsupport (profileRest p (c u) R a) ⊆ tsupport a := tsupport_mul_subset_left
  have far (x) (hx : x ∈ tsupport (profileRest p (c u) R a)) : R≤‖x-c u‖ :=
    pull_far one (c u) hr (tsupport_mul_subset_right hx)
  have smooth : ContDiff ℝ 1 (fun x => 1-pullProfile p (c u) R x) :=
    contDiff_const.sub (pull_smooth hp _ _)
  refine ⟨ha.smooth.mul smooth,ha.compact.mul_right,fun x hx => ha.near x (sub hx),
    fun x hx => ⟨ht.trans (far x hx),hh.trans (far x hx)⟩,?_,?_⟩
  · intro x hx
    rw [profileRest,norm_mul]
    have e := mul_le_mul (ha.size x (sub hx)) (show ‖1-pullProfile p (c u) R x‖≤1 from hp.residual _) (norm_nonneg _) hA
    nlinarith only [e,mul_nonneg hb.le hA]
  · intro x hx d hd
    have g := ((pull_smooth hp (c u) R).differentiable one_ne_zero x).hasFDerivAt
    have e := (ha.smooth.differentiable one_ne_zero x).hasFDerivAt.mul (g.const_sub 1)
    unfold profileRest
    erw [e.fderiv]
    rw [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.neg_apply,smul_eq_mul,smul_eq_mul]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,norm_neg,le_div_iff₀ (hr.trans_le (far x hx))]
    have l := mul_le_mul_of_nonneg_left (slope (c u) R hr x d hd) hA
    have m := mul_le_mul_of_nonneg_right (ha.size x (sub hx))
      (mul_nonneg (norm_nonneg (x-c u)) (norm_nonneg (fderiv ℝ (pullProfile p (c u) R) x d)))
    have n := mul_le_mul (show ‖1-pullProfile p (c u) R x‖≤1 from hp.residual _) (ha.slope x (sub hx) d hd)
      (norm_nonneg _) zero_le_one
    have p := mul_le_mul n (localSize x (sub hx)) (norm_nonneg _) (by positivity)
    linarith only [l,m,p]


theorem profile_identity {p : Direction → ℂ} (hp : InnerProfile p)
    (o : Direction) (hr : 0<R) (ha : PatchAmplitude b δ u A a)
    (hg : ∀ x ∈ tsupport a, ContDiffAt ℝ 1 (planeCarrier f u t) x) :
    (∫ x, a x*planeCarrier f u t x)-(∫ x, profileRest p o R a x*planeCarrier f u t x)=
      R^2 • ∫ y, profileWave (zoomPhase f u o R) (t*R^3) o R a p y := by
  have i := (smooth_product ha.smooth hg).continuous.integrable_of_hasCompactSupport
    (μ := volume) (ha.compact.mul_right (f' := planeCarrier f u t))
  have k : ContDiff ℝ 1 (profileRest p o R a) :=
    ha.smooth.mul (contDiff_const.sub (pull_smooth hp _ _))
  have cp : HasCompactSupport (profileRest p o R a) := ha.compact.mul_right
  have j := (smooth_product k (fun x hx => hg x (tsupport_mul_subset_left hx))).continuous
    |>.integrable_of_hasCompactSupport (μ := volume) cp.mul_right
  rw [←integral_sub i j,plane_dilation o hr]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  have e : pullProfile p o R (magnify o R y)=p y := by
    rw [pullProfile,magnify,add_sub_cancel_left,inv_smul_smul₀ hr.ne']
  have a : -(t*R^3)*(f (u,magnify o R y)/R^3)= -t*f (u,magnify o R y) := by
    field_simp
  simp only [profileRest,e,profileWave,profileWeight,planeCarrier,carrier,zoomPhase,a]
  ring

end Dispersion

end
end SlabHeat3D
