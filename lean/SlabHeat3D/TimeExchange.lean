import SlabHeat3D.TimeVolterra
import SlabHeat3D.TimeDual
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

private theorem response_zero_right (f : H) : responsePair f 0=0 := by
  rw [response_pair_dual,map_zero]

private theorem response_zero_left (f : H) : responsePair 0 f=0 := by
  have h : responsePair 0 f=responsePair f 0 := by unfold responsePair; simp only [mul_comm]
  exact h.trans (response_zero_right f)

/-- Exchange a single time translation on the overlap by extending both slots by zero. -/
theorem lag_section_pair (p : 0<ν) (hl : 0<ℓ) {w : ℝ} (hw : 0≤w) (f g : ParityTimeSpace T) :
    parityTimePair (lagSection p ℓ true f w) g=parityTimePair f (lagSection p ℓ false g w) := by
  let F := fun t => responsePair (timeExtend f t)
    (timeFlight p ℓ false w (timeExtend g (t + -w)))
  have a : parityTimePair (lagSection p ℓ true f w) g=∫ t,F (t+w) := by
    rw [←setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Ioc 0 T)]
    · apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc,lag_section_ae p ℓ true f w] with t ht e
      rw [e,lagValue,time_flight_pair p hl hw]
      simp [F,lagOffset,timeExtend,ht]
    · intro t ht
      simp [F,timeExtend,ht,response_zero_right]
  rw [a,integral_add_right_eq_self,←setIntegral_eq_integral_of_forall_compl_eq_zero
    (s:=Ioc 0 T)]
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc,lag_section_ae p ℓ false g w] with t ht e
    rw [e,lagValue]
    simp [F,lagOffset,timeExtend,ht]
  · intro t ht
    simp [F,timeExtend,ht,response_zero_left]

theorem time_volterra_pair (p : 0<ν) (hl : 0<ℓ) (f g : ParityTimeSpace T) :
    parityTimePair (timeVolterra p ℓ T true f) g=parityTimePair f (timeVolterra p ℓ T false g) := by
  have a := (timeDual g).integral_comp_comm (lag_section_integrable p ℓ true f)
  have b := (timeDual f).integral_comp_comm (lag_section_integrable p ℓ false g)
  refine (time_pair_flip _ _).trans (a.symm.trans (Eq.trans ?_ b))
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
  exact (time_pair_flip _ _).trans (lag_section_pair p hl hw.1.le f g)

end
end SlabHeat3D
