import SlabHeat3D.SourceTimeSimplex
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Interval ContDiff Matrix SchwartzMap

theorem clock_square_integrable {f : ℝ × ℝ → ℂ} (c : Continuous f) (T : ℝ) :
    Integrable f ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc 0 T))) := by
  rw [Measure.prod_restrict]
  exact (c.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

/-- Turn the actual Duhamel simplex into independent clocks before
separating frequencies. S is either the first finite window or Ioi 0. -/
theorem source_time_boxes {T : ℝ} (ht : 0≤T) {S : Set ℝ} (m : MeasurableSet S)
    (sub : Ioc 0 T ⊆ S) (pos : S ⊆ Ioi 0) {w : ℝ → ℂ} (cw : Continuous w)
    (stop : ∀ t,T≤t → w t=0) {f : ℝ → ℝ → ℂ} (cf : Continuous (Function.uncurry f))
    {g : ℝ → ℝ → ℝ → ℂ} (cg : Continuous (fun p : ℝ × ℝ × ℝ => g p.1 p.2.1 p.2.2))
    {a b v : ℂ} {q : ℝ → ℂ} (eq : ∀ t,0≤t → q t=
      (a*(∫ s in 0..t,f s (t-s))+b*(∫ s in 0..t,∫ u in 0..t-s,g s u (t-s-u)))/v) :
    (∫ t in Ioi 0,w t*q t)=
      (a*(∫ s in S,∫ u in Ioc 0 T,w (s+u)*f s u)+
       b*(∫ s in S,∫ p,w (s+(p.1+p.2))*g s p.1 p.2
         ∂(volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc 0 T))))/v := by
  have d {h : ℝ → ℝ → ℂ} (ch : Continuous (Function.uncurry h)) :
      Continuous (fun t => w t*∫ s in 0..t,h s (t-s)) :=
    cw.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f:=fun t s => h s (t-s))
      (ch.comp (continuous_snd.prodMk (continuous_fst.sub continuous_snd))) continuous_id)
  have i := ((d cf).intervalIntegrable 0 T (μ:=volume)).const_mul a
  have j := ((d (h:=fun s r => ∫ u in 0..r,g s u (r-u)) (source_inner_clock cg)).intervalIntegrable
    0 T (μ:=volume)).const_mul b
  rw [extend_source_clock (T:=T) measurableSet_Ioi Ioc_subset_Ioi_self (Subset.refl _)
    (fun t h => by rw [stop t h,zero_mul]),←intervalIntegral.integral_of_le ht]
  trans (∫ t in 0..T,(a*(w t*∫ s in 0..t,f s (t-s))+
    b*(w t*∫ s in 0..t,∫ u in 0..t-s,g s u (t-s-u)))/v)
  · apply intervalIntegral.integral_congr
    intro t h
    rw [uIcc_of_le ht] at h
    dsimp only
    rw [eq t h.1]
    ring
  rw [intervalIntegral.integral_div,intervalIntegral.integral_add i j,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    source_time_shear ht cw stop cf,source_time_simplex ht cw stop cg]
  simp only [intervalIntegral.integral_of_le ht]
  congr 2
  · congr 1
    symm
    apply extend_source_clock m sub pos
    intro s h
    refine (integral_congr_ae ?_).trans (integral_zero _ _)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [stop _ (h.trans (le_add_of_nonneg_right hu.1.le)),zero_mul]
  · congr 1
    have e (s : ℝ) :
        (∫ p,w (s+(p.1+p.2))*g s p.1 p.2
          ∂(volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc 0 T)))=
        ∫ u in Ioc 0 T,∫ v in Ioc 0 T,w (s+(u+v))*g s u v :=
      integral_prod _ (clock_square_integrable
        ((cw.comp (continuous_const.add (continuous_fst.add continuous_snd))).mul
          (cg.comp (continuous_const.prodMk continuous_id))) T)
    simp_rw [e]
    symm
    apply extend_source_clock m sub pos
    intro s h
    refine (integral_congr_ae ?_).trans (integral_zero _ _)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    refine (integral_congr_ae ?_).trans (integral_zero _ _)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    rw [stop _ (h.trans (le_add_of_nonneg_right (add_nonneg hu.1.le hv.1.le))),zero_mul]

end
end SlabHeat3D
