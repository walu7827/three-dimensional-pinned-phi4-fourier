import SlabHeat3D.RidgeChart
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Filter Set

theorem smooth_det_three {A : AngularPoint → RealTriple →L[ℝ] RealTriple} {p : AngularPoint}
    (h : ContDiffAt ℝ 3 A p) : ContDiffAt ℝ 3 (fun x => (A x).det) p := by
  classical
  let b := Module.finBasis ℝ RealTriple
  have eq (x) : (A x).det=(LinearMap.toMatrix b b (A x).toLinearMap).det :=
    (LinearMap.det_toMatrix b _).symm
  simp only [eq,Matrix.det_apply',LinearMap.toMatrix_apply]
  apply ContDiffAt.sum
  intro σ _
  apply contDiffAt_const.mul
  apply contDiffAt_prod
  intro i _
  exact (b.coord (σ i)).toContinuousLinearMap.contDiff.contDiffAt.comp p
    (h.clm_apply (contDiffAt_const (c := b i)))

variable {T U : AngularPoint → RealTriple} {p : AngularPoint}

theorem angle_det_smooth_three (h : ContDiffAt ℝ ⊤ T p) : ContDiffAt ℝ 3 (angleDet T) p := by
  let i := ContinuousLinearMap.inr ℝ Control RealTriple
  have sm : ContDiffAt ℝ 3 (fun x => (fderiv ℝ T x).comp i) p :=
    (h.fderiv_right (by simp)).clm_comp contDiffAt_const
  apply (smooth_det_three sm).congr_of_eventuallyEq
  filter_upwards [h.eventually (by simp)] with x hx
  have a : HasFDerivAt (fun r => (x.1,r)) i x.2 :=
    (hasFDerivAt_const x.1 x.2).prodMk (hasFDerivAt_id x.2)
  have k := (hx.differentiableAt (by simp)).hasFDerivAt.comp x.2 a
  unfold angleDet angleSlice
  erw [k.fderiv]

theorem abs_angle_det_smooth_three (h : ContDiffAt ℝ ⊤ T p) (nz : angleDet T p≠0) :
    ContDiffAt ℝ 3 (fun x => |angleDet T x|) p := by
  have d := angle_det_smooth_three h
  rcases lt_or_gt_of_ne nz with a|a
  · apply d.neg.congr_of_eventuallyEq
    filter_upwards [d.continuousAt.eventually_lt continuousAt_const a] with x hx
    exact abs_of_neg hx
  · apply d.congr_of_eventuallyEq
    filter_upwards [continuousAt_const.eventually_lt d.continuousAt a] with x hx
    exact abs_of_pos hx

structure TransferWindow (b : Control) (z : RealTriple) (P : AngularPoint → Prop) (φ : AngularPoint → ℝ) (η : ℝ)
    (T U : AngularPoint → RealTriple) (χ : AngularPoint → ℝ) : Prop where
  smooth : ContDiff ℝ 3 χ
  compact : HasCompactSupport χ
  inside : ∀ p ∈ tsupport χ, P p
  chart : ∀ p ∈ tsupport χ, ContDiffAt ℝ ⊤ T p ∧
    ContDiffAt ℝ 3 (fun a => |angleDet T a|) p ∧ U (angleLift T p)=p.2 ∧
      phase p.1.1 p.1.2 (T p)=φ p
  covers : ∀ p, dist p (b,z)<η → T (angleLift U p)=p.2 ∧ χ (angleLift U p)=1

theorem AnglePair.window {b : Control} {z : RealTriple} {T U : AngularPoint → RealTriple}
    (h : AnglePair b z T U)
    {P : AngularPoint → Prop} {φ : AngularPoint → ℝ} (room : ∀ᶠ p in 𝓝 ((b,0) : AngularPoint), P p)
    (split : ∀ᶠ p in 𝓝 ((b,0) : AngularPoint), phase p.1.1 p.1.2 (T p)=φ p) :
    ∃ η χ, 0<η ∧ TransferWindow b z P φ η T U χ := by
  have nz := angle_det_ne h.forward (U := U)
    (by simpa [angleLift,h.origin] using h.backward) h.left
  have jac := abs_angle_det_smooth_three h.forward nz
  obtain ⟨r,hr,good⟩ := Metric.eventually_nhds_iff.mp (room.and
    ((h.forward.eventually (by simp)).and ((jac.eventually (by norm_num)).and (h.left.and split))))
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
