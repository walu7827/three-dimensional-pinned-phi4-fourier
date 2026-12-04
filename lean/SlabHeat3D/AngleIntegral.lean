import SlabHeat3D.AngleWeight
namespace SlabHeat3D
open Complex Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Interval Real Topology

namespace Dispersion

open Set

theorem AngleWindow.integral {b : Control} {z : RealTriple} {δ η : ℝ}
    {T U : AngularPoint → RealTriple} {χ : AngularPoint → ℝ} {a : AngularPoint → ℂ}
    (h : AngleWindow b z δ η T U χ) (sub : tsupport a ⊆ Metric.ball (b,z) η)
    (u : Control) (t : ℝ) :
    (∫ y, angleWave u t a y)=∫ r, splitWave z u t (chirp t) (angleWeight χ T a) r := by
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
  have pulled (r) (hr : r ∉ D) : splitWave z u t (chirp t) (angleWeight χ T a) r=0 := by
    have k : χ (u,r)=0 := image_eq_zero_of_notMem_tsupport hr
    simp [splitWave,angleWeight,k]
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero orig,
    ←setIntegral_eq_integral_of_forall_compl_eq_zero pulled,
    integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure RealTriple) meas diff inj]
  exact setIntegral_congr_fun meas (fun r hr => h.density sub u t r hr)

/-- The original angular integral in a rank-one chart. Joint C² cutoffs
can couple all three angles, mass and velocity. -/
theorem rank_one_angle_decay {m : ℝ} (hm : 0<m) {v z : RealTriple}
    (hv : Stationary m v z) (hr : SmallRank m z) :
    ∃ η : ℝ, 0<η ∧ ∀ a : AngularPoint → ℂ, ContDiff ℝ 2 a →
      tsupport a ⊆ Metric.ball ((m,v),z) η →
      ∃ C : ℝ, 0<C ∧ ∀ (u : Control) (t : ℝ), 0<t →
        Integrable (angleWave u t a) ∧ ‖∫ y, angleWave u t a y‖≤C*t^(-((7:ℝ)/6)) := by
  obtain ⟨δ,hd,split⟩ := split_corner_decay hm hv hr
  obtain ⟨T,U,h⟩ := actual_corner_chart hm hv hr
  obtain ⟨η,χ,p,window⟩ := h.window hd
  refine ⟨η,p,?_⟩
  intro a ha sub
  obtain ⟨box,sm⟩ := window.weight ha
  obtain ⟨C,pos,bound⟩ := split _ box sm
  refine ⟨C,pos,?_⟩
  intro u t ht
  rw [window.integral sub]
  exact ⟨angle_wave_integrable ha sub u t,(bound u t ht).2⟩

end Dispersion

end
end SlabHeat3D
