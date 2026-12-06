import SlabHeat3D.PlanarFlux
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Filter Set

theorem core_cube {t : ℝ} (ht : 0<t) : t*(coreRadius t)^3=1 := by
  unfold coreRadius
  rw [←Real.rpow_natCast,←Real.rpow_mul ht.le,
    show -((1:ℝ)/3)*(↑(3:ℕ):ℝ)= -1 by norm_num,Real.rpow_neg_one,mul_inv_cancel₀ ht.ne']

/-- A first derivative can grow like the inverse distance. This includes
a moving inner cutoff at any scale at least the core radius. -/
structure OuterAmplitude (f : PlanePoint → ℝ) (s : ℝ) (c : Control → Direction)
    (b : Control) (δ : ℝ) (u : Control) (t A : ℝ) (a : Direction → ℂ) : Prop where
  smooth : ContDiff ℝ 1 a
  compact : HasCompactSupport a
  near : ∀ x ∈ tsupport a, dist (u,x) (b,0)<δ
  outside : ∀ x ∈ tsupport a, coreRadius t≤‖x-c u‖ ∧
    4*|meanCurv f s (u,c u)|≤‖x-c u‖
  size : ∀ x ∈ tsupport a, ‖a x‖≤A
  slope : ∀ x ∈ tsupport a, ∀ d, coordinate d → ‖fderiv ℝ a x d‖≤A/‖x-c u‖

variable {f : PlanePoint → ℝ} {s t A δ : ℝ} {u b : Control} {c : Control → Direction}
  {a : Direction → ℂ}

theorem corrected_bound (hs : 0<s) (ht : 0<t) (hA : 0≤A)
    (ha : OuterAmplitude f s c b δ u t A a) {x : Direction} (hx : x ∈ tsupport a)
    (hf : ContDiffAt ℝ ⊤ f (u,x)) (hb : BoundedHessian f s (u,x) ‖x-c u‖) :
    let R := coreRadius t
    let g := corrected (a*planeCarrier f u t) (a*planeField f s R t u ex)
      (a*planeField f s R t u ey)
    ‖g x‖≤((1+32*s)*A/t)*‖x-c u‖/min (gradDen R (planeGrad f s u) x) (‖x-c u‖^4) := by
  have hp := (core_scale ht).1
  have hr := hp.trans_le (ha.outside x hx).1
  have e (d) (hd : coordinate d) := field_error hf hr hp hs ht hA hb hd ha.smooth
    (ha.size x hx) (ha.slope x hx d hd)
  have k : ‖a x*planeCarrier f u t x‖≤A := by
    rw [norm_mul,planeCarrier,carrier_unit,mul_one]
    exact ha.size x hx
  exact combine_flux hp (ha.outside x hx).1 ht (core_cube ht) hA _ _ _ k
    (e ex (Or.inl rfl)) (e ey (Or.inr rfl))

theorem outer_integral (h : CubicAt f (b,0) s⁻¹) (hs : 0<s) (hc : Centered f s b c) :
    ∃ δ K : ℝ, 0<δ ∧ 0<K ∧ ∀ (u : Control) (t A : ℝ), 0<t → 0≤A →
      ∀ a, OuterAmplitude f s c b δ u t A a →
      ‖∫ x, a x*planeCarrier f u t x‖≤K*A*t^(-((2:ℝ)/3)) := by
  obtain ⟨δ,hd,good⟩ := Metric.eventually_nhds_iff.mp
    ((gradient_separation h hs.ne' hc).and
      ((outer_hessian h hs.ne' hc).and (h.smooth.eventually (by simp))))
  obtain ⟨K,hk,sum⟩ := outer_summation
  refine ⟨δ,K*(1+32*s),hd,by positivity,?_⟩
  intro u t A ht hA a ha
  let R := coreRadius t
  let F := planeField f s R t u
  let g := corrected (a*planeCarrier f u t) (a*F ex) (a*F ey)
  have r := (core_scale ht).1
  have smooth (x) (hx : x ∈ tsupport a) : ContDiffAt ℝ ⊤ f (u,x) :=
    (good (y := (u,x)) (ha.near x hx)).2.2
  have sep : SeparatedOn (planeGrad f s u) (c u) (tsupport a) := by
    intro x hx
    exact (good (y := (u,x)) (ha.near x hx)).1 (ha.outside x hx).2
  have e : (∫ x, a x*planeCarrier f u t x)=∫ x in tsupport a, g x :=
    compact_identity ha.smooth ha.compact
      (fun x hx => (field_smooth (smooth x hx) r s t ex).1)
      (fun x hx => (field_smooth (smooth x hx) r s t ex).2)
      (fun x hx => (field_smooth (smooth x hx) r s t ey).2)
  have l := sum _ _ _ R ((1+32*s)*A/t) g r (by positivity) sep
    (fun x hx => (ha.outside x hx).1) (fun x hx => corrected_bound hs ht hA ha hx
      (smooth x hx) ((good (y := (u,x)) (ha.near x hx)).2.1 (ha.outside x hx).2))
  rw [e]
  apply (norm_integral_le_lintegral_norm g).trans
  apply (ENNReal.toReal_mono ENNReal.ofReal_ne_top l).trans
  rw [ENNReal.toReal_ofReal (by unfold R; positivity),←(core_scale ht).2.2]
  unfold R
  exact le_of_eq (by ring)

theorem actual_outer_integral {m : ℝ} (hm : 0<m) {v z : RealTriple} (hs : Stationary m v z)
    (hr : SmallRank m z) :
    ∃ (c : Control → Direction) (δ K : ℝ), Centered (planar z) (centerScale m) (m,v) c ∧
      0<δ ∧ 0<K ∧ ∀ (u : Control) (t A : ℝ), 0<t → 0≤A →
      ∀ a, OuterAmplitude (planar z) (centerScale m) c (m,v) δ u t A a →
      ‖∫ x, planarWave z u t a x‖≤K*A*t^(-((2:ℝ)/3)) := by
  have h := actual_cubic_at hm hs hr
  have p := center_scale_pos hm
  obtain ⟨c,hc⟩ := moving_center h p.ne'
  obtain ⟨δ,K,hd,hk,e⟩ := outer_integral h p hc
  refine ⟨c,δ,K,hc,hd,hk,?_⟩
  intro u t A ht hA a ha
  have eq : planarWave z u t a=fun x => a x*planeCarrier (planar z) u t x :=
    funext fun x => mul_comm _ _
  rw [eq]
  exact e u t A ht hA a ha

end Dispersion

end
end SlabHeat3D
