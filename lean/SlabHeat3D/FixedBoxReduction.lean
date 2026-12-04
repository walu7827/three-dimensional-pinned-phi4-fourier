import SlabHeat3D.ZoomCurvature
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Filter

/-- The scaled patch cannot contain a Hessian of rank zero. -/
theorem fixed_box_trace {f : PlanePoint → ℝ} {s : ℝ} {c : Control → Direction} {u : Control}
    (h : OnFixedBox f s c u (1/8)) (y : Direction) (hy : ‖y‖≤2) :
    let H := fderiv ℝ (fderiv ℝ (zoomPhase f u (c u) (innerRadius f s c u))) y
    1/4≤|s*(H ex ex+H ey ey)| := by
  obtain ⟨k,g⟩ := h
  obtain ⟨a,b,_,_⟩ := g y hy
  rw [abs_le] at a b
  dsimp only
  rw [le_abs]
  rcases abs_eq (by norm_num : (0:ℝ)≤1/4) |>.mp k with e|e
  · left
    linarith only [a,b,e]
  · right
    linarith only [a,b,e]

/-- The same center works in the two time regimes and in the arbitrarily
accurate Hessian comparison on the entire support of the fixed cutoff. -/
theorem fixed_box_reduction {m : ℝ} (hm : 0<m) {v z : RealTriple} (hs : Stationary m v z)
    (hr : SmallRank m z) :
    let b : Control := (m,v)
    let s := centerScale m
    ∃ (c : Control → Direction) (δ K : ℝ), Centered (planar z) s b c ∧ 0<δ ∧ 0<K ∧
      (∀ ε : ℝ, 0<ε → ∀ᶠ u in 𝓝 b, 0 < innerRadius (planar z) s c u →
        OnFixedBox (planar z) s c u ε) ∧
      ∀ (u : Control) (t A : ℝ), 0<t → 0≤A →
        ∀ a, PatchAmplitude b δ u A a →
          let R := innerRadius (planar z) s c u
          let J := ∫ x, planarWave z u t a x
          (R≤coreRadius t → ‖J‖≤K*A*t^(-((2:ℝ)/3))) ∧
          (coreRadius t<R → 1<t*R^3 ∧ R^2*(t*R^3)^(-((2:ℝ)/3))=t^(-((2:ℝ)/3)) ∧
            ‖J-R^2 • zoomIntegral (planar z) u (c u) R (t*R^3) a‖≤K*A*t^(-((2:ℝ)/3))) := by
  obtain ⟨c,δ,K,hc,hd,hk,e⟩ := actual_inner_reduction hm hs hr
  refine ⟨c,δ,K,hc,hd,hk,fun _ he =>
    fixed_box_curvature (actual_cubic_at hm hs hr) (center_scale_pos hm) hc he,?_⟩
  intro u t A ht hA a ha R J
  have g := e u t A ht hA a ha
  constructor
  · intro l
    rw [innerRemainder,if_pos l,sub_zero] at g
    exact g
  · intro l
    obtain ⟨p,eq,k⟩ := inner_scaled ht a l
    rw [eq] at g
    exact ⟨p,k,g⟩

end Dispersion

end
end SlabHeat3D
