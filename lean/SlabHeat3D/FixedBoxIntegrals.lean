import SlabHeat3D.PatchIntegrals
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Set Filter

/-- The same finite cover supports both estimates. R is bounded above
only to control the derivative of the actual rescaled amplitude. -/
theorem fixed_oscillation_cover :
    ∃ (ρ : ℝ) (J : Finset Direction), 0<ρ ∧
      (∀ y ∈ J, ‖y‖≤2) ∧
      (∀ z : Direction, ‖z‖≤2 → ∃ y ∈ J, ‖z-y‖<ρ/2) ∧
      ∀ {m : ℝ} (_hm : 0<m) {v z : RealTriple}, Stationary m v z → SmallRank m z →
        ∀ c, Centered (planar z) (centerScale m) (m,v) c →
          ∀ᶠ u in 𝓝 ((m,v) : Control),
            let R := innerRadius (planar z) (centerScale m) c u
            let F := zoomPhase (planar z) u (c u) R
            0<R → R≤1 ∧ ∀ y ∈ J, ∃ (e n : Direction) (j : Bool),
              OscPatch F (centerScale m) (typePatch y ρ) e n j := by
  obtain ⟨ρ,J,p,b,cover,h⟩ := fixed_box_type
  refine ⟨ρ,J,p,b,cover,?_⟩
  intro m hm v z hv hr c hc
  have t := actual_cubic_at hm hv hr
  have s := center_scale_pos hm
  let R := innerRadius (planar z) (centerScale m) c
  have zero : R (m,v)=0 := by simp [R,innerRadius,(center_height t hc).2]
  have radius : ContinuousAt R (m,v) :=
    continuousAt_const.mul ((center_height t hc).1.continuousAt.abs)
  have small : ∀ᶠ u in 𝓝 ((m,v) : Control), R u<1 :=
    radius.tendsto.eventually (gt_mem_nhds (by rw [zero]; norm_num))
  filter_upwards [small,h hm hv hr c hc,fixed_box_jets t s hc (by norm_num : (0:ℝ)<1)]
    with u k a d
  intro r F pos
  refine ⟨k.le,?_⟩
  intro y hy
  obtain ⟨e,n,j,q⟩ := a pos y hy
  exact ⟨e,n,j,q,fun _ hw => d pos _ hw.1⟩

/-- Return a stationary strip of the actual fixed-box integrand to the
original time power. The cost includes its radius and tangential length. -/
theorem original_strip_bound :
    ∃ K : ℝ, 0<K ∧
    ∀ {m : ℝ} (_hm : 0<m) {v z : RealTriple} {u : Control} {c : Control → Direction}
      {δ A t r a b ρ : ℝ} {w : Direction → ℂ} {y o e n : Direction} {j : Bool} {g : ℝ → ℝ},
      let s := centerScale m
      let R := innerRadius (planar z) s c u
      let F := zoomPhase (planar z) u (c u) R
      let W := zoomWeight (c u) R w
      a≤b → 0<r → 0<t → coreRadius t<R → R≤1 → 0≤A →
      PatchAmplitude (m,v) δ u A w →
      OscPatch F s (typePatch y ρ) e n j →
      LevelSegment F (typePatch y ρ) o e n g 0 a b →
      (∀ x ∈ Icc a b, ∀ q ∈ Icc (-r) r, levelPath o e n g x+q • n ∈ typePatch y ρ) →
      let I := fun x => ∫ q in (-r)..r, carrier (t*R^3) (F (levelPath o e n g x+q • n))*
        W (levelPath o e n g x+q • n)
      IntervalIntegrable I volume a b ∧
      ‖R^2 • (∫ x in a..b, I x)‖≤stripCost s r (b-a) 1 K (25*K)*A*t^(-((2:ℝ)/3)) := by
  obtain ⟨K,hk,amp⟩ := zoom_weight
  refine ⟨K,hk,?_⟩
  intro m hm v z u c δ A t r a b ρ w y o e n j g s R F W hab hr ht big le ha hw h seg inside I
  have pos := (core_scale ht).1.trans big
  obtain ⟨time,eq⟩ := scaled_time ht big
  obtain ⟨int,bound⟩ := weighted_strip_decay hab time.le hr (center_scale_pos hm) ha
    (mul_nonneg hk.le ha) h seg inside (amp hw ha (c u) R pos le)
  refine ⟨int,?_⟩
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg R)]
  apply (mul_le_mul_of_nonneg_left bound (sq_nonneg R)).trans
  have cost : stripCost s r (b-a) A (K*A) (25*(K*A))=stripCost s r (b-a) 1 K (25*K)*A := by
    unfold stripCost leadingCost comparisonCost
    ring
  change R^2*(stripCost s r (b-a) A (K*A) (25*(K*A))*(t*R^3)^(-((2:ℝ)/3)))≤_
  rw [cost,mul_left_comm,eq]

end Dispersion

end
end SlabHeat3D
