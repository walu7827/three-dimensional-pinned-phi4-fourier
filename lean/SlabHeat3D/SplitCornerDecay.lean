import SlabHeat3D.TransverseFubini
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Set

/-- A single neighborhood works for every joint weight. The constant
depending on the weight is chosen before the control and time. -/
theorem split_corner_decay {m : ℝ} (hm : 0<m) {v z : RealTriple}
    (hv : Stationary m v z) (hr : SmallRank m z) :
    ∃ δ : ℝ, 0<δ ∧ ∀ w, FiberBox (m,v) δ w → ContDiff ℝ 2 w →
      ∃ C : ℝ, 0<C ∧ ∀ (u : Control) (t : ℝ), 0<t →
        Integrable (splitWave z u t (chirp t) w) ∧
        ‖∫ r, splitWave z u t (chirp t) w r‖≤C*t^(-((7:ℝ)/6)) := by
  obtain ⟨η,K,he,hk,bound⟩ := uniform_planar_decay hm hv hr
  obtain ⟨r,p,near⟩ := Metric.eventually_nhds_iff.mp
    ((actual_cubic_at hm hv hr).smooth.eventually (by simp))
  refine ⟨min r η,lt_min p he,?_⟩
  intro w h sm
  obtain ⟨A,ha,slice⟩ := h.cross.slice (cross_smooth sm)
  refine ⟨24*K*A,by positivity,?_⟩
  intro u t ht
  have good (x : Direction) (hx : dist (u,x) ((m,v),0)<min r η) :
      ContinuousAt (planeCarrier (planar z) u t) x :=
    (field_smooth (near (y := (u,x)) (lt_min_iff.mp hx).1) one_pos 1 t ex).1.continuousAt
  refine ⟨split_integrable h sm.continuous good (chirp_cont t),?_⟩
  let J := fun q : ℝ => chirpInt t q*(∫ x, planarWave z u t (fun y => crossD w (u,q,y)) x)
  have zero (q : ℝ) (hq : 1 < |q|) : J q=0 := by
    have a (x : Direction) : crossD w (u,q,x)=0 :=
      image_eq_zero_of_notMem_tsupport (fun k => hq.not_ge (h.cross.inside _ k).1.le)
    simp only [J,planarWave,a,mul_zero,integral_zero]
  have b (q : ℝ) (hq : |q|≤1) :
      ‖J q‖≤12*t^(-((1:ℝ)/2))*(K*A*t^(-((2:ℝ)/3))) := by
    unfold J
    rw [norm_mul]
    exact mul_le_mul (chirp_bound ht hq)
      (bound u t A ht ha.le _ ((slice u q).enlarge (min_le_right _ _))).2
      (norm_nonneg _) (by positivity)
  rw [split_identity h sm good,norm_neg,restrict_line zero_le_one zero]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (a := -1) (b := 1)
    (f := J) (C := 12*t^(-((1:ℝ)/2))*(K*A*t^(-((2:ℝ)/3)))) (by
      rw [Set.uIoc_of_le (by norm_num : (-1:ℝ)≤1)]
      exact fun q hq => b q (abs_le.mpr (Ioc_subset_Icc_self hq)))).trans
  have e : t^(-((7:ℝ)/6))=t^(-((1:ℝ)/2))*t^(-((2:ℝ)/3)) := by
    rw [←Real.rpow_add ht]
    norm_num
  rw [e]
  norm_num
  exact le_of_eq (by ring)

end Dispersion

end
end SlabHeat3D
