import SlabHeat3D.LevelInterval
import SlabHeat3D.BoxJets
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Filter Set

def typePatch (y : Direction) (ρ : ℝ) : Set Direction :=
  {z | ‖z‖≤2 ∧ ‖z-y‖≤ρ}

structure PatchType (F : Direction → ℝ) (s : ℝ) (V : Set Direction)
    (e n : Direction) (j : Bool) : Prop where
  normal : ∀ z ∈ V, GoodNormal F s z e n
  exists_level : ∀ z ∈ V, ∃ b, NormalLevel F z e n b
  along : ∀ (y : Direction) (I : Set ℝ) (b : ℝ → ℝ) (L : ℝ), IsOpen I →
    (∀ t ∈ I, ContDiffAt ℝ ⊤ b t) →
    (∀ t ∈ I, levelPath y e n b t ∈ V) →
    (∀ t ∈ I, dir F n (levelPath y e n b t)=L) →
    ∀ t ∈ I, orderAt j s (fun r => F (levelPath y e n b r)-L*b r) t

theorem stationary_patch {F : Direction → ℝ} {s : ℝ} {V : Set Direction}
    {y e n : Direction} {j : Bool} (h : PatchType F s V e n j)
    {I : Set ℝ} {b : ℝ → ℝ} (hi : IsOpen I) (hb : ∀ t ∈ I, ContDiffAt ℝ ⊤ b t)
    (hv : ∀ t ∈ I, levelPath y e n b t ∈ V)
    (hz : ∀ t ∈ I, dir F n (levelPath y e n b t)=0) :
    ∀ t ∈ I, orderAt j s (fun r => F (levelPath y e n b r)) t := by
  simpa only [zero_mul,sub_zero] using h.along y I b 0 hi hb hv hz

/-- The radius and centers are selected even before the reference mass
and velocity. The direction and order may depend on the parameters and
the patch, but not on the point, the graph, or the normal level. -/
theorem fixed_box_type :
    ∃ (ρ : ℝ) (J : Finset Direction), 0<ρ ∧
      (∀ y ∈ J, ‖y‖≤2) ∧
      (∀ z : Direction, ‖z‖≤2 → ∃ y ∈ J, ‖z-y‖<ρ/2) ∧
      ∀ {m : ℝ} (_hm : 0<m) {v z : RealTriple}, Stationary m v z → SmallRank m z →
        ∀ c, Centered (planar z) (centerScale m) (m,v) c →
          ∀ᶠ u in 𝓝 ((m,v) : Control),
            let R := innerRadius (planar z) (centerScale m) c u
            let F := zoomPhase (planar z) u (c u) R
            0<R → ∀ y ∈ J, ∃ (e n : Direction) (j : Bool),
              PatchType F (centerScale m) (typePatch y ρ) e n j := by
  obtain ⟨ρ,hρ,sel⟩ := uniform_orders_of_comparison
  obtain ⟨J,hJ,cover⟩ := (isCompact_closedBall (0:Direction) 2).elim_nhds_subcover
    (fun y => Metric.ball y (ρ/2)) (fun y _ => Metric.ball_mem_nhds y (half_pos hρ))
  have inBox : ∀ y ∈ J, ‖y‖≤2 := by simpa [Metric.mem_closedBall] using hJ
  refine ⟨ρ,J,hρ,inBox,?_,?_⟩
  · intro z hz
    have k := cover (show z ∈ Metric.closedBall (0:Direction) 2 by
      simpa [Metric.mem_closedBall] using hz)
    obtain ⟨y,hy,hz⟩ := mem_iUnion₂.mp k
    exact ⟨y,hy,by simpa only [Metric.mem_ball,dist_eq_norm] using hz⟩
  intro m hm v z hv hr c hc
  have t := actual_cubic_at hm hv hr
  have s := center_scale_pos hm
  filter_upwards [fixed_box_curvature t s hc hρ,
    fixed_box_jets t s hc (by norm_num : (0:ℝ)<1/1024)] with u a b
  intro R F pos y hy
  obtain ⟨e,n,j,k⟩ := sel _ _ _ _ s (a pos) (b pos) y (inBox y hy)
  refine ⟨e,n,j,fun w hw => (k w hw.1 hw.2).1,fun w hw => (k w hw.1 hw.2).2.1,?_⟩
  intro o I g L hi hb hv hl
  exact order_along_level (V := typePatch y ρ) (fun w hw => (k w hw.1 hw.2).2.2) hi hb hv hl

end Dispersion

end
end SlabHeat3D
