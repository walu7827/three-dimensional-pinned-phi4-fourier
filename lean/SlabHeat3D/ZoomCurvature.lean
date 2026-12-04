import SlabHeat3D.ZoomDerivatives
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Filter Set

def OnFixedBox (f : PlanePoint → ℝ) (s : ℝ) (c : Control → Direction)
    (u : Control) (ε : ℝ) : Prop :=
  let R := innerRadius f s c u
  let q := meanCurv f s (u,c u)/R
  |q|=1/4 ∧ ∀ y : Direction, ‖y‖≤2 →
    let H := fderiv ℝ (fderiv ℝ (zoomPhase f u (c u) R)) y
    |s*H ex ex-(q+y.1)|≤ε ∧ |s*H ey ey-(q-y.1)|≤ε ∧
    |s*H ex ey+y.2|≤ε ∧ |s*H ey ex+y.2|≤ε

theorem fixed_box_curvature {f : PlanePoint → ℝ} {s : ℝ} {b : Control}
    {c : Control → Direction} (h : CubicAt f (b,0) s⁻¹) (hs : 0<s) (hc : Centered f s b c)
    {ε : ℝ} (he : 0<ε) :
    ∀ᶠ u in 𝓝 b, 0 < innerRadius f s c u → OnFixedBox f s c u ε := by
  let R := innerRadius f s c
  let P := fun w : Control × Direction => zoomPoint w.1 (c w.1) (R w.1) w.2
  have zero : R b=0 := by simp [R,innerRadius,(center_height h hc).2]
  have radius : ContinuousAt R b :=
    continuousAt_const.mul ((center_height h hc).1.continuousAt.abs)
  have localMap (d : Direction) : Tendsto P (𝓝 (b,d)) (𝓝 (b,0)) := by
    have r : ContinuousAt (fun w : Control × Direction => R w.1) (b,d) :=
      radius.comp (f := Prod.fst) (g := R) (x := (b,d)) continuousAt_fst
    have e : ContinuousAt P (b,d) :=
      continuousAt_fst.prodMk ((hc.smooth.continuousAt.comp continuousAt_fst).add
        (r.smul continuousAt_snd))
    have eq : P (b,d)=(b,0) := by simp [P,zoomPoint,magnify,zero,hc.origin]
    simpa only [eq] using e.tendsto
  have k := (centered_matrix h hs.ne' hc (half_pos he)).and (h.smooth.eventually (by simp))
  have tube {Q : PlanePoint → Prop} (hq : ∀ᶠ p in 𝓝 ((b,0) : PlanePoint), Q p) :
      ∀ᶠ u in 𝓝 b, ∀ y ∈ Metric.closedBall (0:Direction) 2, Q (P (u,y)) := by
    apply (isCompact_closedBall (0:Direction) 2).eventually_forall_of_forall_eventually
    exact fun d _ => (localMap d).eventually hq
  have all := tube k
  filter_upwards [all] with u good hr
  change 0<R u at hr
  refine ⟨?_,?_⟩
  · rw [abs_div,abs_of_pos hr,div_eq_iff hr.ne']
    unfold R innerRadius
    ring
  intro y hy
  obtain ⟨a,g⟩ := good y (by simpa [Metric.mem_closedBall] using hy)
  have diff : (P (u,y)).2-c (P (u,y)).1=R u • y := by simp [P,zoomPoint,magnify]
  change ContDiffAt ℝ ⊤ f (zoomPoint u (c u) (R u) y) at g
  dsimp only at a
  rw [diff,norm_smul,Real.norm_eq_abs,abs_of_pos hr] at a
  have v : ε/2*(R u*‖y‖)≤ε*R u := by
    nlinarith only [mul_le_mul_of_nonneg_left hy (mul_pos he hr).le]
  have scale (x w j : ℝ) (l : |s*x-(w+R u*j)|≤ε/2*(R u*‖y‖)) :
      |s*(x/R u)-(w/R u+j)|≤ε := by
    rw [show s*(x/R u)-(w/R u+j)=(s*x-(w+R u*j))/R u by field_simp,
      abs_div,abs_of_pos hr,div_le_iff₀ hr]
    exact l.trans v
  have cross (x : ℝ) (l : |s*x+R u*y.2|≤ε/2*(R u*‖y‖)) :
      |s*(x/R u)+y.2|≤ε := by
    rw [show s*(x/R u)+y.2=(s*x+R u*y.2)/R u by field_simp,
      abs_div,abs_of_pos hr,div_le_iff₀ hr]
    exact l.trans v
  change let q := meanCurv f s (u,c u)/R u
         let H := fderiv ℝ (fderiv ℝ (zoomPhase f u (c u) (R u))) y
         |s*H ex ex-(q+y.1)|≤ε ∧ |s*H ey ey-(q-y.1)|≤ε ∧
         |s*H ex ey+y.2|≤ε ∧ |s*H ey ex+y.2|≤ε
  dsimp only
  rw [zoom_hessian g hr,zoom_hessian g hr,zoom_hessian g hr,zoom_hessian g hr]
  refine ⟨scale _ _ _ a.1,?_,cross _ a.2.2.1,cross _ a.2.2.2⟩
  rw [sub_eq_add_neg (meanCurv _ _ _ / _)]
  apply scale
  rw [mul_neg,←sub_eq_add_neg]
  exact a.2.1

end Dispersion

end
end SlabHeat3D
