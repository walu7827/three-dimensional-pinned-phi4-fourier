import SlabHeat3D.AngleDeterminant
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Filter Set

structure CornerChart (b : Control) (z : RealTriple) (T U : AngularPoint → RealTriple) : Prop where
  forward : ContDiffAt ℝ ⊤ T (b,0)
  backward : ContDiffAt ℝ ⊤ U (b,z)
  origin : T (b,0)=z
  center : U (b,z)=0
  left : ∀ᶠ p in 𝓝 ((b,0) : AngularPoint), U (angleLift T p)=p.2
  right : ∀ᶠ p in 𝓝 ((b,z) : AngularPoint), T (angleLift U p)=p.2
  split : ∀ᶠ p in 𝓝 ((b,0) : AngularPoint),
    phase p.1.1 p.1.2 (T p)=planar z (p.1,p.2.2)-p.2.1^2

theorem actual_corner_chart {m : ℝ} (hm : 0<m) {v z : RealTriple}
    (hv : Stationary m v z) (hr : SmallRank m z) :
    ∃ T U, CornerChart (m,v) z T U := by
  obtain ⟨inv,a,b,c,d,l,r⟩ := angular_chart hm hv hr
  let P := fun p : AngularPoint => ((p.1,p.2.2),p.2.1)
  let Q := fun p : LocalPoint => (p.2,p.1.2)
  let T := fun p => (toAngles z inv (P p)).2
  let U := fun p => Q (fromAngles z p)
  have sp : ContDiffAt ℝ ⊤ P (((m,v),0) : AngularPoint) := by unfold P; fun_prop
  have sq : ContDiff ℝ ⊤ Q := by unfold Q; fun_prop
  have k := sp.continuousAt.tendsto.eventually r
  refine ⟨T,U,(a.comp (g := toAngles z inv) (f := P) _ sp).snd,sq.contDiffAt.comp _ b,congrArg Prod.snd c,congrArg Q d,?_,?_,?_⟩
  · filter_upwards [k] with p hp
    exact congrArg Q hp.1
  · filter_upwards [l] with p hp
    exact congrArg Prod.snd hp
  · exact k.mono fun _ hp => hp.2.2

/-- A cutoff in the split variables equals one on every inverse image
of the original support. Its full closed support lies in the chart. -/
structure AngleWindow (b : Control) (z : RealTriple) (δ η : ℝ)
    (T U : AngularPoint → RealTriple) (χ : AngularPoint → ℝ) : Prop where
  smooth : ContDiff ℝ 2 χ
  compact : HasCompactSupport χ
  inside : ∀ p ∈ tsupport χ, |p.2.1|<1 ∧ dist (p.1,p.2.2) (b,0)<δ
  chart : ∀ p ∈ tsupport χ, ContDiffAt ℝ ⊤ T p ∧
    ContDiffAt ℝ 2 (fun a => |angleDet T a|) p ∧ U (angleLift T p)=p.2 ∧
      phase p.1.1 p.1.2 (T p)=planar z (p.1,p.2.2)-p.2.1^2
  covers : ∀ p, dist p (b,z)<η → T (angleLift U p)=p.2 ∧ χ (angleLift U p)=1

theorem CornerChart.window {b : Control} {z : RealTriple} {T U : AngularPoint → RealTriple}
    (h : CornerChart b z T U) {δ : ℝ} (hd : 0<δ) :
    ∃ η χ, 0<η ∧ AngleWindow b z δ η T U χ := by
  have nz := angle_det_ne h.forward (U := U)
    (by simpa [angleLift,h.origin] using h.backward) h.left
  have jac := abs_angle_det_smooth h.forward nz
  have a : ∀ᶠ p in 𝓝 ((b,0) : AngularPoint), |p.2.1|<1 :=
    (show Continuous (fun p : AngularPoint => |p.2.1|) by fun_prop).continuousAt.eventually_lt
      continuousAt_const (by simp)
  have d : ∀ᶠ p in 𝓝 ((b,0) : AngularPoint), dist (p.1,p.2.2) (b,0)<δ :=
    (show Continuous (fun p : AngularPoint => dist (p.1,p.2.2) (b,0)) by fun_prop).continuousAt.eventually_lt
      continuousAt_const (by simpa using hd)
  obtain ⟨r,hr,good⟩ := Metric.eventually_nhds_iff.mp ((a.and d).and
    ((h.forward.eventually (by simp)).and ((jac.eventually (by norm_num)).and (h.left.and h.split))))
  let χ : ContDiffBump ((b,0) : AngularPoint) := ⟨r/4,r/2,by positivity,by linarith⟩
  have sub (p) (hp : p ∈ tsupport (χ : AngularPoint → ℝ)) : dist p (b,0)<r := by
    rw [χ.tsupport_eq,Metric.mem_closedBall] at hp
    change dist p (b,0)≤r/2 at hp
    linarith
  have lim : Tendsto (angleLift U) (𝓝 (b,z)) (𝓝 (b,0)) := by
    have c : ContinuousAt (angleLift U) (b,z) := continuousAt_fst.prodMk h.backward.continuousAt
    simpa only [angleLift,h.center] using c.tendsto
  obtain ⟨η,p,cover⟩ := Metric.eventually_nhds_iff.mp (h.right.and (lim.eventually χ.eventuallyEq_one))
  exact ⟨η,χ,p,χ.contDiff,χ.hasCompactSupport,fun x hx => (good (sub x hx)).1,
    fun x hx => (good (sub x hx)).2,fun _ hx => cover hx⟩

end Dispersion

end
end SlabHeat3D
