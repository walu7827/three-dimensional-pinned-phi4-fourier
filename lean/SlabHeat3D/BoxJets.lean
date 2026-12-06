import SlabHeat3D.LevelType
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Filter Set
open scoped JetNorm
set_option maxHeartbeats 800000

section
variable {X : Type*} [TopologicalSpace X] {x : X} {P N D : X → PlanePoint}
    {f : PlanePoint → ℝ}

theorem continuous_third_eval (h : ContDiffAt ℝ ⊤ f (P x)) (hp : ContinuousAt P x)
    (hn : ContinuousAt N x) (hd : ContinuousAt D x) :
    ContinuousAt (fun w => tensor3 f (P w) (N w) (D w) (D w)) x := by
  have a : ContinuousAt (fun w => thirdMap f (P w) (N w)) x :=
    ContinuousAt.clm_apply (𝕜 := ℝ) (E := PlanePoint) (F := PlanePoint →L[ℝ] PlanePoint →L[ℝ] ℝ)
      (X := X) (x := x) (f := fun w => thirdMap f (P w)) ((third_smooth h).continuousAt.comp hp) hn
  exact (a.clm_apply hd).clm_apply hd

theorem continuous_fourth_eval (h : ContDiffAt ℝ ⊤ f (P x)) (hp : ContinuousAt P x)
    (hd : ContinuousAt D x) :
    ContinuousAt (fun w => tensor4 f (P w) (D w) (D w) (D w) (D w)) x := by
  have a : ContinuousAt (fun w => tensor4 f (P w) (D w)) x :=
    ContinuousAt.clm_apply (𝕜 := ℝ) (E := PlanePoint)
      (F := PlanePoint →L[ℝ] PlanePoint →L[ℝ] PlanePoint →L[ℝ] ℝ)
      (X := X) (x := x) (f := fun w => tensor4 f (P w)) ((fourth_smooth h).continuousAt.comp hp) hd
  have b : ContinuousAt (fun w => tensor4 f (P w) (D w) (D w)) x :=
    ContinuousAt.clm_apply (𝕜 := ℝ) (E := PlanePoint) (F := PlanePoint →L[ℝ] PlanePoint →L[ℝ] ℝ)
      (f := fun w => tensor4 f (P w) (D w)) a hd
  exact (b.clm_apply hd).clm_apply hd
end

/-- Joint compactness includes the variable directions. The radius can
vanish at the limiting parameter, so the comparison uses unscaled tensors
until after the uniform neighborhood has been selected. -/
theorem fixed_box_jets {f : PlanePoint → ℝ} {s : ℝ} {b : Control}
    {c : Control → Direction} (h : CubicAt f (b,0) s⁻¹) (hs : 0<s) (hc : Centered f s b c)
    {ε : ℝ} (he : 0<ε) :
    ∀ᶠ u in 𝓝 b, 0 < innerRadius f s c u → ∀ y : Direction, ‖y‖≤2 →
      JetComparison (zoomPhase f u (c u) (innerRadius f s c u)) s y ε := by
  let R := innerRadius f s c
  let P := fun w : Control × Direction × Direction × Direction =>
    zoomPoint w.1 (c w.1) (R w.1) w.2.1
  let N := fun w : Control × Direction × Direction × Direction => axis w.2.2.1
  let D := fun w : Control × Direction × Direction × Direction => axis w.2.2.2
  have zero : R b=0 := by simp [R,innerRadius,(center_height h hc).2]
  have radius : ContinuousAt R b :=
    continuousAt_const.mul ((center_height h hc).1.continuousAt.abs)
  let K := Metric.closedBall (0:Direction) 2
  let L := Metric.closedBall (0:Direction) 25
  have compact : IsCompact (K ×ˢ L ×ˢ L) :=
    (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have tube : ∀ᶠ u in 𝓝 b, ∀ v ∈ K ×ˢ L ×ˢ L,
      let w := (u,v)
      ContDiffAt ℝ ⊤ f (P w) ∧
      |s*tensor3 f (P w) (N w) (D w) (D w)-cubicForm v.2.1 v.2.2|<ε ∧
      |s*(R u*tensor4 f (P w) (D w) (D w) (D w) (D w))|<ε := by
    apply compact.eventually_forall_of_forall_eventually
    intro v _
    have r : ContinuousAt (fun w : Control × Direction × Direction × Direction => R w.1) (b,v) :=
      radius.comp (f := Prod.fst) (g := R) (x := (b,v)) continuousAt_fst
    have e : ContinuousAt P (b,v) :=
      continuousAt_fst.prodMk ((hc.smooth.continuousAt.comp continuousAt_fst).add
        (r.smul continuousAt_snd.fst))
    have eq : P (b,v)=(b,0) := by simp [P,zoomPoint,magnify,zero,hc.origin]
    have g : ContDiffAt ℝ ⊤ f (P (b,v)) := eq.symm ▸ h.smooth
    have cn : ContinuousAt N (b,v) := continuousAt_const.prodMk continuousAt_snd.snd.fst
    have cd : ContinuousAt D (b,v) := continuousAt_const.prodMk continuousAt_snd.snd.snd
    have poly : ContinuousAt (fun w : Control × Direction × Direction × Direction =>
        cubicForm w.2.2.1 w.2.2.2) (b,v) := by unfold cubicForm; fun_prop
    have t := (((continuousAt_const (y := s)).mul
      (continuous_third_eval g e cn cd)).sub poly).abs
    have q := ((continuousAt_const (y := s)).mul (r.mul (continuous_fourth_eval g e cd))).abs
    refine (e.tendsto.eventually (g.eventually (by simp))).and
      ((t.tendsto.eventually (gt_mem_nhds ?_)).and (q.tendsto.eventually (gt_mem_nhds ?_)))
    · change |s*tensor3 f (P (b,v)) (axis v.2.1) (axis v.2.2) (axis v.2.2)-
        cubicForm v.2.1 v.2.2|<ε
      rwa [eq,reference_tensor h hs,sub_self,abs_zero]
    · simp [zero,he]
  filter_upwards [tube] with u k hr y hy
  have a (n d : Direction) (hn : ‖n‖≤25) (hd : ‖d‖≤25) :=
    k (y,n,d) ⟨by simpa [K,Metric.mem_closedBall] using hy,
      by simpa [L,Metric.mem_closedBall] using hn,by simpa [L,Metric.mem_closedBall] using hd⟩
  have sm : ContDiffAt ℝ ⊤ f (zoomPoint u (c u) (innerRadius f s c u) y) :=
    (a 0 0 (by norm_num) (by norm_num)).1
  refine ⟨zoom_phase_smooth sm,fun n d hn hd => ?_,fun d hd => ?_⟩
  · rw [zoom_third sm hr]
    exact (a n d hn hd).2.1.le
  · rw [zoom_fourth sm hr]
    exact (a d d hd hd).2.2.le

end Dispersion

end
end SlabHeat3D
