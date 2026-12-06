import SlabHeat3D.TimeFubini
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

theorem time_volterra_field (p : 0<ν) (ℓ : ℝ) (s : Bool) (f : ParityTimeSpace T) :
    ∀ᵐ t ∂W(T), (timeVolterra p ℓ T s f t : H)=
      ∫ w in Ioc 0 T,(lagValue p ℓ s f w t : H) := by
  filter_upwards [time_volterra_ae p ℓ s f,(lag_value_integrable p ℓ s f).prod_left_ae] with t e i
  rw [e]
  exact (slabParity.subtypeL.integral_comp_comm i).symm

/-- Use any representative of the input. This permits direct substitution
of the projected continuous response in (116). -/
theorem time_volterra_forward (p : 0<ν) (hl : 0<ℓ) (f : ParityTimeSpace T)
    {y : ℝ → H} (ey : (fun t => (f t : H)) =ᵐ[W(T)] y) :
    (fun t => (timeVolterra p ℓ T false f t : H)) =ᵐ[W(T)] slabVolterra p ℓ y := by
  filter_upwards [time_volterra_field p ℓ false f,ae_restrict_mem measurableSet_Ioc] with t e ht
  have v := (Measure.measurePreserving_sub_left volume t).quasiMeasurePreserving.ae
    ((ae_restrict_iff' measurableSet_Ioc).mp ey)
  rw [e,slabVolterra,integral_Ioc_eq_integral_Ioo (y:=t),←integral_indicator measurableSet_Ioo,
    ←integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards [v] with w a
  by_cases hw : w ∈ Ioo 0 t
  · have u : w ∈ Ioc 0 T := ⟨hw.1,hw.2.le.trans ht.2⟩
    have b : t-w ∈ Ioc 0 T := ⟨sub_pos.mpr hw.2,(sub_le_self _ hw.1.le).trans ht.2⟩
    rw [indicator_of_mem u,indicator_of_mem hw,lagValue,time_flight_forward p hl hw.1.le]
    change rayTransport p false _ (jointCollision p (timeExtend f (t-w)))=_
    rw [timeExtend,indicator_of_mem b,a b]
  · rw [indicator_of_notMem hw]
    by_cases u : w ∈ Ioc 0 T
    · have b : t-w ∉ Ioc 0 T := fun h => hw ⟨u.1,sub_pos.mp h.1⟩
      rw [indicator_of_mem u,lagValue]
      change (timeFlight p ℓ false w ((Ioc 0 T).indicator (⇑f) (t-w)) : H)=0
      rw [indicator_of_notMem b,map_zero,Submodule.coe_zero]
    · rw [indicator_of_notMem u]

theorem time_volterra_backward (p : 0<ν) (hl : 0<ℓ) (f : ParityTimeSpace T) :
    ∀ᵐ t ∂W(T), (timeVolterra p ℓ T true f t : H)=
      ∫ w in Ioc 0 (T-t),jointCollision p (rayTransport p true (w/ℓ) (f (t+w))) := by
  filter_upwards [time_volterra_field p ℓ true f,ae_restrict_mem measurableSet_Ioc] with t e ht
  rw [e,←integral_indicator measurableSet_Ioc,←integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  refine ae_of_all _ fun w => ?_
  by_cases hw : w ∈ Ioc 0 (T-t)
  · have u : w ∈ Ioc 0 T := ⟨hw.1,hw.2.trans (sub_le_self _ ht.1.le)⟩
    have b : t+w ∈ Ioc 0 T := ⟨add_pos ht.1 hw.1,by linarith [hw.2]⟩
    rw [indicator_of_mem u,indicator_of_mem hw,lagValue,time_flight_backward p hl hw.1.le]
    simp only [lagOffset,↓reduceIte,timeExtend,indicator_of_mem b]
  · rw [indicator_of_notMem hw]
    by_cases u : w ∈ Ioc 0 T
    · have b : t+w ∉ Ioc 0 T := fun h => hw ⟨u.1,by linarith [h.2]⟩
      rw [indicator_of_mem u,lagValue]
      change (timeFlight p ℓ true w ((Ioc 0 T).indicator (⇑f) (t+w)) : H)=0
      rw [indicator_of_notMem b,map_zero,Submodule.coe_zero]
    · rw [indicator_of_notMem u]

end
end SlabHeat3D
