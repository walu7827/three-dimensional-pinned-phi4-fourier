import SlabHeat3D.CutAmplitude
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Filter

def innerRadius (f : PlanePoint → ℝ) (s : ℝ) (c : Control → Direction) (u : Control) :=
  4*|meanCurv f s (u,c u)|

def innerRemainder (f : PlanePoint → ℝ) (s : ℝ) (c : Control → Direction) (u : Control)
    (t : ℝ) (a : Direction → ℂ) :=
  if innerRadius f s c u≤coreRadius t then (0:ℂ)
  else ∫ x, insideCut (c u) (innerRadius f s c u) a x*planeCarrier f u t x

variable {f : PlanePoint → ℝ} {s : ℝ} {b : Control} {c : Control → Direction}

theorem remove_outer (h : CubicAt f (b,0) s⁻¹) (hs : 0<s) (hc : Centered f s b c) :
    ∃ δ K : ℝ, 0<δ ∧ 0<K ∧ ∀ (u : Control) (t A : ℝ), 0<t → 0≤A →
      ∀ a, PatchAmplitude b δ u A a →
        ‖(∫ x, a x*planeCarrier f u t x)-innerRemainder f s c u t a‖≤
          K*A*t^(-((2:ℝ)/3)) := by
  obtain ⟨δ,K,hd,hk,outer⟩ := outer_integral h hs hc
  obtain ⟨B,hb,slope⟩ := cut_slope
  have near : ContinuousAt (fun p : PlanePoint => ‖p.2-c p.1‖) (b,0) :=
    (continuousAt_snd.sub (hc.smooth.continuousAt.comp continuousAt_fst)).norm
  have small := near.eventually_lt continuousAt_const
    (show ‖(0:Direction)-c b‖<1 by simp [hc.origin])
  obtain ⟨η,he,good⟩ := Metric.eventually_nhds_iff.mp
    (small.and (h.smooth.eventually (by simp)))
  refine ⟨min δ η,K*(1+B)+16,lt_min hd he,by positivity,?_⟩
  intro u t A ht hA a ha
  have aδ : PatchAmplitude b δ u A a :=
    ⟨ha.smooth,ha.compact,fun x hx => (lt_min_iff.mp (ha.near x hx)).1,ha.size,ha.slope⟩
  have localGood (x) (hx : x ∈ tsupport a) :=
    good (y := (u,x)) (lt_min_iff.mp (ha.near x hx)).2
  have g (x) (hx : x ∈ tsupport a) : ContDiffAt ℝ 1 (planeCarrier f u t) x :=
    (field_smooth (localGood x hx).2 (core_scale ht).1 s t ex).1
  have rem (R : ℝ) (rt : coreRadius t≤R) (rh : innerRadius f s c u≤R) :
      ‖(∫ x, a x*planeCarrier f u t x)-
        (∫ x, insideCut (c u) R a x*planeCarrier f u t x)‖≤
        K*((1+B)*A)*t^(-((2:ℝ)/3)) := by
    rw [cut_integral _ _ ha g]
    exact outer u t _ ht (by positivity) _ (outside_amplitude hb slope aδ hA
      (fun x hx => (localGood x hx).1.le) ((core_scale ht).1.trans_le rt) rt rh)
  rw [innerRemainder]
  split
  next hsmall =>
    rw [sub_zero]
    have size := inside_size (c u) (core_scale ht).1 ha hA (planeCarrier f u t)
      (fun _ => carrier_unit _ _)
    rw [mul_pow,(core_scale ht).2.1] at size
    apply (norm_le_norm_sub_add _ _).trans
    exact (add_le_add (rem _ le_rfl hsmall) size).trans (le_of_eq (by ring))
  next hbig =>
    apply (rem _ (le_of_not_ge hbig) le_rfl).trans
    have p : 0≤16*A*t^(-((2:ℝ)/3)) := by positivity
    linarith only [p]

theorem actual_inner_reduction {m : ℝ} (hm : 0<m) {v z : RealTriple} (hs : Stationary m v z)
    (hr : SmallRank m z) :
    ∃ (c : Control → Direction) (δ K : ℝ), Centered (planar z) (centerScale m) (m,v) c ∧
      0<δ ∧ 0<K ∧ ∀ (u : Control) (t A : ℝ), 0<t → 0≤A →
      ∀ a, PatchAmplitude (m,v) δ u A a →
      ‖(∫ x, planarWave z u t a x)-innerRemainder (planar z) (centerScale m) c u t a‖≤
        K*A*t^(-((2:ℝ)/3)) := by
  have h := actual_cubic_at hm hs hr
  have p := center_scale_pos hm
  obtain ⟨c,hc⟩ := moving_center h p.ne'
  obtain ⟨δ,K,hd,hk,e⟩ := remove_outer h p hc
  refine ⟨c,δ,K,hc,hd,hk,?_⟩
  intro u t A ht hA a ha
  have eq : planarWave z u t a=fun x => a x*planeCarrier (planar z) u t x :=
    funext fun x => mul_comm _ _
  rw [eq]
  exact e u t A ht hA a ha

theorem reference_planar_decay {m : ℝ} (hm : 0<m) {v z : RealTriple} (hs : Stationary m v z)
    (hr : SmallRank m z) :
    ∃ δ K : ℝ, 0<δ ∧ 0<K ∧ ∀ t A : ℝ, 0<t → 0≤A →
      ∀ a, PatchAmplitude (m,v) δ (m,v) A a →
        ‖∫ x, planarWave z (m,v) t a x‖≤K*A*t^(-((2:ℝ)/3)) := by
  obtain ⟨c,δ,K,hc,hd,hk,e⟩ := actual_inner_reduction hm hs hr
  refine ⟨δ,K,hd,hk,?_⟩
  intro t A ht hA a ha
  have k := (center_height (actual_cubic_at hm hs hr) hc).2
  have h : innerRadius (planar z) (centerScale m) c (m,v)≤coreRadius t := by
    simpa [innerRadius,k] using (core_scale ht).1.le
  simpa only [innerRemainder,if_pos h,sub_zero] using e (m,v) t A ht hA a ha

end Dispersion

end
end SlabHeat3D
