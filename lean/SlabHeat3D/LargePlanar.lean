import SlabHeat3D.ProfileRest
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Set Filter

theorem PatchAmplitude.enlarge {b u : Control} {δ η A : ℝ} {a : Direction → ℂ}
    (h : PatchAmplitude b δ u A a) (le : δ≤η) : PatchAmplitude b η u A a :=
  ⟨h.smooth,h.compact,fun x hx => (h.near x hx).trans_le le,h.size,h.slope⟩

theorem actual_squares {m : ℝ} (hm : 0<m) {v z : RealTriple} (hv : Stationary m v z)
    (hr : SmallRank m z) {c : Control → Direction}
    (hc : Centered (planar z) (centerScale m) (m,v) c) :
    ∃ L : ℝ, 0<L ∧ L≤1 ∧ ∀ᶠ u in 𝓝 ((m,v) : Control),
      let R := innerRadius (planar z) (centerScale m) c u
      0<R → R≤1 ∧ SquareFamily (zoomPhase (planar z) u (c u) R) (centerScale m) L := by
  obtain ⟨ρ,J,p,_,cover,h⟩ := fixed_oscillation_cover
  refine ⟨min 1 (ρ/2),by positivity,min_le_left _ _,?_⟩
  filter_upwards [h hm hv hr c hc] with u hu R pos
  refine ⟨(hu pos).1,?_⟩
  intro o ho
  obtain ⟨y,hy,near⟩ := cover o (by linarith)
  obtain ⟨e,n,j,q⟩ := (hu pos).2 y hy
  exact ⟨y,ρ,e,n,j,square_patch p q ho near⟩

theorem large_planar {f : PlanePoint → ℝ} {s : ℝ} {b : Control} {c : Control → Direction}
    (h : CubicAt f (b,0) s⁻¹) (hs : 0<s) (hc : Centered f s b c)
    {L : ℝ} (hl : 0<L) (le : L≤1)
    (family : ∀ᶠ u in 𝓝 b, let R := innerRadius f s c u
      0<R → R≤1 ∧ SquareFamily (zoomPhase f u (c u) R) s L) :
    ∃ δ K : ℝ, 0<δ ∧ 0<K ∧ ∀ (u : Control) (t A : ℝ), 0<t → 0≤A →
      coreRadius t < innerRadius f s c u → ∀ a, PatchAmplitude b δ u A a →
        ‖∫ x, a x*planeCarrier f u t x‖≤K*A*t^(-((2:ℝ)/3)) := by
  obtain ⟨p,M,hp,hm,est,one⟩ := inner_profile hs hl le
  obtain ⟨B,hb,slope⟩ := pull_slope hp
  obtain ⟨δ,K,hd,hk,outer⟩ := outer_integral h hs hc
  have near : ContinuousAt (fun q : PlanePoint => ‖q.2-c q.1‖) (b,0) :=
    (continuousAt_snd.sub (hc.smooth.continuousAt.comp continuousAt_fst)).norm
  have small := near.eventually_lt continuousAt_const
    (show ‖(0:Direction)-c b‖<1 by simp [hc.origin])
  have fst : Tendsto (fun q : PlanePoint => q.1) (𝓝 (b,0)) (𝓝 b) := continuousAt_fst
  obtain ⟨η,he,good⟩ := Metric.eventually_nhds_iff.mp
    (small.and ((h.smooth.eventually (by simp)).and (fst.eventually family)))
  refine ⟨min δ η,M+K*(1+B),lt_min hd he,by positivity,?_⟩
  intro u t A ht hA big a ha
  let R := innerRadius f s c u
  have pos : 0<R := (core_scale ht).1.trans big
  have localGood (x) (hx : x ∈ tsupport a) :=
    good (y := (u,x)) (lt_min_iff.mp (ha.near x hx)).2
  by_cases empty : ∀ x, x ∉ tsupport a
  · simp only [fun x => image_eq_zero_of_notMem_tsupport (empty x),zero_mul,integral_zero,norm_zero]
    positivity
  push Not at empty
  obtain ⟨x,hx⟩ := empty
  obtain ⟨smallR,squares⟩ := (localGood x hx).2.2 pos
  obtain ⟨time,eq⟩ := scaled_time ht big
  have inner := (est (o := c u) squares time.le ha hA pos smallR).2
  have out := outer u t _ ht (by positivity) _ (profile_rest_amplitude hp one hb slope
    (ha.enlarge (min_le_left δ η)) hA (fun y hy => (localGood y hy).1.le) pos big.le le_rfl)
  apply (norm_le_norm_sub_add _ (∫ y, profileRest p (c u) R a y*planeCarrier f u t y)).trans
  rw [profile_identity hp _ pos ha (fun y hy =>
    (field_smooth (localGood y hy).2.1 (core_scale ht).1 s t ex).1),
    norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg R)]
  apply (add_le_add (mul_le_mul_of_nonneg_left inner (sq_nonneg R)) out).trans
  change R^2*(M*A*(t*R^3)^(-((2:ℝ)/3)))+_≤_
  rw [mul_left_comm,show R^2*(t*R^3)^(-((2:ℝ)/3))=_ from eq]
  exact le_of_eq (by ring)

end Dispersion

end
end SlabHeat3D
