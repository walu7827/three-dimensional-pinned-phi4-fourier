import SlabHeat3D.TimeVolterra
import SlabHeat3D.WindowIntegral
namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1200000
local notation "W(" x ")" => Measure.restrict (volume : Measure ℝ) (Ioc 0 x)
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
variable {ν ℓ T : ℝ}

theorem lag_value_integrable (p : 0<ν) (ℓ : ℝ) (s : Bool) (f : ParityTimeSpace T) :
    Integrable (Function.uncurry (lagValue p ℓ s f)) (Measure.prod W(T) W(T)) := by
  have a := lag_value_meas p ℓ s f
  apply (integrable_prod_iff a.aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ fun w => (lag_value_mem p ℓ s f w).integrable (by norm_num),?_⟩
  apply ((lag_section_integrable p ℓ s f).norm.const_mul
    (Real.sqrt (volume.real (Ioc 0 T)))).mono' (a.norm.integral_prod_right'.aestronglyMeasurable)
  refine ae_of_all _ fun w => ?_
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  refine le_trans (le_of_eq ?_) (window_norm_integral (lagSection p ℓ s f w))
  apply integral_congr_ae
  filter_upwards [lag_section_ae p ℓ s f w] with t e
  exact congrArg norm e.symm

theorem time_volterra_ae (p : 0<ν) (ℓ : ℝ) (s : Bool) (f : ParityTimeSpace T) :
    ⇑(timeVolterra p ℓ T s f) =ᵐ[W(T)] fun t => ∫ w in Ioc 0 T,lagValue p ℓ s f w t := by
  have i := lag_value_integrable p ℓ s f
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun _ _ _ => ((Lp.memLp (timeVolterra p ℓ T s f)).integrable (by norm_num)).integrableOn)
    (fun _ _ _ => i.integral_prod_right.integrableOn)
  intro E _ _
  have k : Integrable (Function.uncurry (lagValue p ℓ s f))
      (Measure.prod W(T) (Measure.restrict W(T) E)) := by
    have u := i.integrableOn (s:=univ ×ˢ E)
    rw [IntegrableOn,←Measure.prod_restrict,Measure.restrict_univ] at u
    exact u
  have a := (windowIntegral T E).integral_comp_comm (lag_section_integrable p ℓ s f)
  refine a.symm.trans (Eq.trans ?_ (integral_integral_swap (f:=lagValue p ℓ s f) k))
  apply integral_congr_ae
  refine ae_of_all _ fun w => ?_
  change (∫ t in E,lagSection p ℓ s f w t ∂W(T))=_
  exact integral_congr_ae (ae_restrict_of_ae (lag_section_ae p ℓ s f w))

end
end SlabHeat3D
