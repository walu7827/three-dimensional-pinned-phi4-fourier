import SlabHeat3D.AngleTransfer
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Filter Set

variable {b : Control} {z : RealTriple} {η : ℝ} {P : AngularPoint → Prop} {φ : AngularPoint → ℝ}
  {T U : AngularPoint → RealTriple} {χ : AngularPoint → ℝ} {a : AngularPoint → ℂ}

def localWave (φ : AngularPoint → ℝ) (u : Control) (t : ℝ) (w : AngularPoint → ℂ) (r : RealTriple) :=
  carrier t (φ (u,r))*w (u,r)

theorem TransferWindow.weight (h : TransferWindow b z P φ η T U χ) (ha : ContDiff ℝ 3 a) :
    HasCompactSupport (angleWeight χ T a) ∧
    (∀ p ∈ tsupport (angleWeight χ T a), P p) ∧ ContDiff ℝ 3 (angleWeight χ T a) := by
  refine ⟨IsCompact.of_isClosed_subset h.compact (isClosed_tsupport _) angle_weight_support,
    fun p hp => h.inside p (angle_weight_support hp),?_⟩
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases k : p ∈ tsupport χ
  · obtain ⟨sm,d,_⟩ := h.chart p k
    have c : ContDiffAt ℝ 3 (angleLift T) p :=
      contDiffAt_fst.prodMk (sm.of_le (by simp))
    exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp p h.smooth.contDiffAt).mul
      (Complex.ofRealCLM.contDiff.contDiffAt.comp p d)).mul (ha.contDiffAt.comp p c)
  exact (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    (notMem_tsupport_iff_eventuallyEq.mp (fun x => k (angle_weight_support x)))

theorem TransferWindow.density (h : TransferWindow b z P φ η T U χ)
    (sub : tsupport a ⊆ Metric.ball (b,z) η) (u : Control) (t : ℝ)
    (r : RealTriple) (hr : (u,r) ∈ tsupport χ) :
    |(fderiv ℝ (angleSlice T u) r).det| • angleWave u t a (angleSlice T u r)=
      localWave φ u t (angleWeight χ T a) r := by
  obtain ⟨_,_,left,eq⟩ := h.chart (u,r) hr
  have cut : (χ (u,r) : ℂ)*a (angleLift T (u,r))=a (angleLift T (u,r)) := by
    by_cases k : angleLift T (u,r) ∈ tsupport a
    · have one := (h.covers _ (Metric.mem_ball.mp (sub k))).2
      have back : angleLift U (angleLift T (u,r))=(u,r) := Prod.ext rfl left
      rw [back] at one
      simp [one]
    · simp [image_eq_zero_of_notMem_tsupport k]
  change |angleDet T (u,r)| • (carrier t (phase u.1 u.2 (T (u,r)))*a (angleLift T (u,r)))=_
  change phase u.1 u.2 (T (u,r))=φ (u,r) at eq
  rw [eq,Complex.real_smul]
  unfold localWave angleWeight
  linear_combination -((|angleDet T (u,r)| : ℝ):ℂ)*carrier t (φ (u,r))*cut

theorem TransferWindow.integral {b : Control} {z : RealTriple} {η : ℝ}
    {T U : AngularPoint → RealTriple} {χ : AngularPoint → ℝ} {a : AngularPoint → ℂ}
    (h : TransferWindow b z P φ η T U χ) (sub : tsupport a ⊆ Metric.ball (b,z) η)
    (u : Control) (t : ℝ) :
    (∫ y, angleWave u t a y)=∫ r, localWave φ u t (angleWeight χ T a) r := by
  letI : (volume : Measure RealTriple).IsAddHaarMeasure :=
    by
      change ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))).IsAddHaarMeasure
      exact Measure.prod.instIsAddHaarMeasure _ _
  let D := (fun r : RealTriple => (u,r)) ⁻¹' tsupport χ
  have meas : MeasurableSet D :=
    ((isClosed_tsupport χ).preimage (continuous_const.prodMk continuous_id)).measurableSet
  have inj : InjOn (angleSlice T u) D := by
    intro r hr s hs eq
    have a := (h.chart (u,r) hr).2.2.1
    have b := (h.chart (u,s) hs).2.2.1
    have k : angleLift T (u,r)=angleLift T (u,s) := Prod.ext rfl eq
    rw [k] at a
    exact a.symm.trans b
  have diff (r) (hr : r ∈ D) :
      HasFDerivWithinAt (angleSlice T u) (fderiv ℝ (angleSlice T u) r) D r :=
    ((slice_smooth (h.chart (u,r) hr).1).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  have orig (y) (hy : y ∉ angleSlice T u '' D) : angleWave u t a y=0 := by
    have k : (u,y) ∉ tsupport a := by
      intro mem
      obtain ⟨eq,one⟩ := h.covers _ (Metric.mem_ball.mp (sub mem))
      apply hy
      refine ⟨U (u,y),?_,eq⟩
      change angleLift U (u,y) ∈ tsupport χ
      by_contra out
      exact zero_ne_one ((image_eq_zero_of_notMem_tsupport out).symm.trans one)
    simp [angleWave,image_eq_zero_of_notMem_tsupport k]
  have pulled (r) (hr : r ∉ D) : localWave φ u t (angleWeight χ T a) r=0 := by
    have k : χ (u,r)=0 := image_eq_zero_of_notMem_tsupport hr
    simp [localWave,angleWeight,k]
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero orig,
    ←setIntegral_eq_integral_of_forall_compl_eq_zero pulled,
    integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure RealTriple) meas diff inj]
  exact setIntegral_congr_fun meas (fun r hr => h.density sub u t r hr)

end Dispersion

end
end SlabHeat3D
