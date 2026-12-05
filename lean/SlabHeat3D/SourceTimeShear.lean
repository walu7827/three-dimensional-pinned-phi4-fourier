import SlabHeat3D.PhysicalSourceDuhamel
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

open scoped Interval ContDiff Matrix SchwartzMap

/-- Exchange the two nonnegative times, including the diagonal only
once up to null endpoints. The support condition is on total time. -/
theorem source_time_shear {T : ℝ} (ht : 0≤T) {w : ℝ → ℂ} (cw : Continuous w)
    (stop : ∀ t,T≤t → w t=0) {f : ℝ → ℝ → ℂ} (cf : Continuous (Function.uncurry f)) :
    (∫ t in 0..T,w t*∫ s in 0..t,f s (t-s))=
      ∫ s in 0..T,∫ u in 0..T,w (s+u)*f s u := by
  let m := volume.restrict (Ioc 0 T)
  let g := fun t s => w t*f s (t-s)
  let z := fun t s => if s≤t then g t s else 0
  have c : Continuous (Function.uncurry g) :=
    (cw.comp continuous_fst).mul (cf.comp (continuous_snd.prodMk (continuous_fst.sub continuous_snd)))
  have i : Integrable (Function.uncurry z) (m.prod m) := by
    have j : Integrable (Function.uncurry g) (m.prod m) := by
      rw [show m=volume.restrict (Ioc 0 T) from rfl,Measure.prod_restrict]
      exact (c.continuousOn.integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    exact j.indicator (measurableSet_le measurable_snd measurable_fst : MeasurableSet {p : ℝ × ℝ | p.2≤p.1})
  have a : ∀ᵐ t ∂m,t ∈ Ioc 0 T := ae_restrict_mem measurableSet_Ioc
  rw [intervalIntegral.integral_of_le ht,intervalIntegral.integral_of_le ht]
  refine Eq.trans ?_ ((integral_integral_swap (f:=z) i).trans ?_)
  · apply integral_congr_ae
    filter_upwards [a] with t h
    change _=∫ s,(Iic t).indicator (g t) s ∂m
    have e : Iic t ∩ Ioc 0 T=Ioc 0 t := by
      ext y
      exact ⟨fun v => ⟨v.2.1,v.1⟩,fun v => ⟨v.2,v.1,v.2.trans h.2⟩⟩
    rw [integral_indicator measurableSet_Iic,show m=volume.restrict (Ioc 0 T) from rfl,
      Measure.restrict_restrict measurableSet_Iic,e,intervalIntegral.integral_of_le h.1.le,←integral_const_mul]
  · apply integral_congr_ae
    filter_upwards [a] with s h
    change (∫ t,(Ici s).indicator (fun t => g t s) t ∂m)=_
    have e : Ici s ∩ Ioc 0 T=Icc s T := by
      ext y
      exact ⟨fun v => ⟨v.1,v.2.2⟩,fun v => ⟨v.1,h.1.trans_le v.1,v.2⟩⟩
    rw [integral_indicator measurableSet_Ici,show m=volume.restrict (Ioc 0 T) from rfl,
      Measure.restrict_restrict measurableSet_Ici,e,integral_Icc_eq_integral_Ioc]
    have l : T≤s+T := le_add_of_nonneg_left h.1.le
    have q := setIntegral_eq_of_subset_of_forall_diff_eq_zero (μ:=volume)
      (f:=fun t => g t s) measurableSet_Ioc (Ioc_subset_Ioc (le_refl s) l) (by
        intro t v
        have b : T≤t := le_of_not_ge fun u => v.2 ⟨v.1.1,u⟩
        simp [g,stop t b])
    rw [←q,←intervalIntegral.integral_of_le (h.2.trans l),
      show (∫ t in s..s+T,g t s)=(∫ u in 0..T,g (s+u) s) by
        simpa only [add_zero] using (intervalIntegral.integral_comp_add_left (a:=0) (b:=T) (fun t => g t s) s).symm ]
    simp [g]

end
end SlabHeat3D
