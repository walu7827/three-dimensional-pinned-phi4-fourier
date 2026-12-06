import SlabHeat3D.LargePlanar
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

/-- The constant and the support neighborhood are chosen before the
moving mass and velocity, the time and the complex amplitude. -/
theorem uniform_planar_decay {m : ℝ} (hm : 0<m) {v z : RealTriple} (hv : Stationary m v z)
    (hr : SmallRank m z) :
    ∃ δ K : ℝ, 0<δ ∧ 0<K ∧ ∀ (u : Control) (t A : ℝ), 0<t → 0≤A →
      ∀ a, PatchAmplitude (m,v) δ u A a →
        Integrable (planarWave z u t a) ∧
        ‖∫ x, planarWave z u t a x‖≤K*A*t^(-((2:ℝ)/3)) := by
  have h := actual_cubic_at hm hv hr
  have s := center_scale_pos hm
  obtain ⟨c,δ,K,hc,hd,hk,_,base⟩ := fixed_box_reduction hm hv hr
  obtain ⟨L,hl,le,family⟩ := actual_squares hm hv hr hc
  obtain ⟨η,M,he,hm',large⟩ := large_planar h s hc hl le family
  obtain ⟨r,p,good⟩ := Metric.eventually_nhds_iff.mp (h.smooth.eventually (by simp))
  refine ⟨min r (min δ η),max K M,lt_min p (lt_min hd he),hk.trans_le (le_max_left _ _),?_⟩
  intro u t A ht ha a hw
  have eq : planarWave z u t a=fun x => a x*planeCarrier (planar z) u t x :=
    funext fun _ => mul_comm _ _
  constructor
  · rw [eq]
    have sm := smooth_product (b := planeCarrier (planar z) u t) hw.smooth (fun x hx =>
      (field_smooth (good (y := (u,x)) (lt_min_iff.mp (hw.near x hx)).1)
        (core_scale ht).1 (centerScale m) t ex).1)
    exact sm.continuous.integrable_of_hasCompactSupport hw.compact.mul_right
  have mono {D : ℝ} (k : D≤max K M) :
      D*A*t^(-((2:ℝ)/3))≤max K M*A*t^(-((2:ℝ)/3)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right k ha) (by positivity)
  rcases le_or_gt (innerRadius (planar z) (centerScale m) c u) (coreRadius t) with small|big
  · have b := base u t A ht ha a (hw.enlarge ((min_le_right _ _).trans (min_le_left _ _)))
    exact (b.1 small).trans (mono (le_max_left _ _))
  · rw [eq]
    exact (large u t A ht ha big a (hw.enlarge ((min_le_right _ _).trans
      (min_le_right _ _)))).trans (mono (le_max_right _ _))

/-- Recover the entire original box with its original cutoff, even at
the edge. Both comparisons use the same physical amplitude. -/
theorem whole_box_decay {m : ℝ} (hm : 0<m) {v z : RealTriple} (hv : Stationary m v z)
    (hr : SmallRank m z) :
    ∃ (c : Control → Direction) (δ K : ℝ), Centered (planar z) (centerScale m) (m,v) c ∧
      0<δ ∧ 0<K ∧ ∀ (u : Control) (t A : ℝ), 0<t → 0≤A →
        ∀ a, PatchAmplitude (m,v) δ u A a →
          let R := innerRadius (planar z) (centerScale m) c u
          coreRadius t<R →
            ‖zoomIntegral (planar z) u (c u) R (t*R^3) a‖≤K*A*(t*R^3)^(-((2:ℝ)/3)) := by
  obtain ⟨c,δ,K,hc,hd,hk,_,base⟩ := fixed_box_reduction hm hv hr
  obtain ⟨η,M,he,hM,full⟩ := uniform_planar_decay hm hv hr
  refine ⟨c,min δ η,K+M,hc,lt_min hd he,add_pos hk hM,?_⟩
  intro u t A ht ha a hw R big
  let J := ∫ x, planarWave z u t a x
  let I := zoomIntegral (planar z) u (c u) R (t*R^3) a
  have pos : 0<R := (core_scale ht).1.trans big
  have out := ((base u t A ht ha a (hw.enlarge (min_le_left _ _))).2 big).2.2
  have total := (full u t A ht ha a (hw.enlarge (min_le_right _ _))).2
  apply le_of_mul_le_mul_left _ (by positivity : 0<R^2)
  rw [mul_left_comm (R^2), (scaled_time ht big).2,add_mul,add_mul]
  have k := norm_le_norm_sub_add (R^2 • I) J
  rw [norm_sub_rev,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg R)] at k
  exact k.trans (add_le_add out total)

end Dispersion

end
end SlabHeat3D
