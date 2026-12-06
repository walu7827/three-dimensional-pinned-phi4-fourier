import SlabHeat3D.SplitCornerDecay
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Filter

def angleLift (T : AngularPoint → RealTriple) (p : AngularPoint) : AngularPoint := (p.1,T p)

def angleSlice (T : AngularPoint → RealTriple) (u : Control) (r : RealTriple) := T (u,r)

def angleDet (T : AngularPoint → RealTriple) (p : AngularPoint) :=
  (fderiv ℝ (angleSlice T p.1) p.2).det

theorem smooth_det {A : AngularPoint → RealTriple →L[ℝ] RealTriple} {p : AngularPoint}
    (h : ContDiffAt ℝ 2 A p) : ContDiffAt ℝ 2 (fun x => (A x).det) p := by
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

theorem slice_smooth (h : ContDiffAt ℝ ⊤ T p) :
    ContDiffAt ℝ ⊤ (angleSlice T p.1) p.2 :=
  h.comp (f := fun r => (p.1,r)) p.2 (contDiffAt_const.prodMk contDiffAt_id)

theorem angle_det_smooth (h : ContDiffAt ℝ ⊤ T p) : ContDiffAt ℝ 2 (angleDet T) p := by
  let i := ContinuousLinearMap.inr ℝ Control RealTriple
  have sm : ContDiffAt ℝ 2 (fun x => (fderiv ℝ T x).comp i) p :=
    (h.fderiv_right (by simp)).clm_comp contDiffAt_const
  apply (smooth_det sm).congr_of_eventuallyEq
  filter_upwards [h.eventually (by simp)] with x hx
  have a : HasFDerivAt (fun r => (x.1,r)) i x.2 :=
    (hasFDerivAt_const x.1 x.2).prodMk (hasFDerivAt_id x.2)
  have k := (hx.differentiableAt (by simp)).hasFDerivAt.comp x.2 a
  unfold angleDet angleSlice
  erw [k.fderiv]

theorem angle_det_ne (h : ContDiffAt ℝ ⊤ T p) (k : ContDiffAt ℝ ⊤ U (angleLift T p))
    (left : ∀ᶠ a in 𝓝 p, U (angleLift T a)=a.2) : angleDet T p≠0 := by
  have a := ((slice_smooth h).differentiableAt (by simp)).hasFDerivAt
  have b := ((slice_smooth k).differentiableAt (by simp)).hasFDerivAt
  have eq : id =ᶠ[𝓝 p.2] angleSlice U p.1 ∘ angleSlice T p.1 := by
    have c : ContinuousAt (fun r : RealTriple => (p.1,r)) p.2 := continuousAt_const.prodMk continuousAt_id
    filter_upwards [c.tendsto.eventually left] with r hr
    exact hr.symm
  have e := ((b.comp p.2 a).congr_of_eventuallyEq eq).unique (hasFDerivAt_id p.2)
  let D := (fderiv ℝ (angleSlice T p.1) p.2).toLinearMap
  let E := (fderiv ℝ (angleSlice U p.1) (T p)).toLinearMap
  have inv : E.comp D=LinearMap.id := congrArg ContinuousLinearMap.toLinearMap e
  have d := LinearMap.det_comp E D
  rw [inv,LinearMap.det_id] at d
  change LinearMap.det D≠0
  intro zero
  rw [zero,mul_zero] at d
  exact one_ne_zero d

theorem abs_angle_det_smooth (h : ContDiffAt ℝ ⊤ T p) (nz : angleDet T p≠0) :
    ContDiffAt ℝ 2 (fun x => |angleDet T x|) p := by
  have d := angle_det_smooth h
  rcases lt_or_gt_of_ne nz with a|a
  · apply d.neg.congr_of_eventuallyEq
    filter_upwards [d.continuousAt.eventually_lt continuousAt_const a] with x hx
    exact abs_of_neg hx
  · apply d.congr_of_eventuallyEq
    filter_upwards [continuousAt_const.eventually_lt d.continuousAt a] with x hx
    exact abs_of_pos hx

end Dispersion

end
end SlabHeat3D
