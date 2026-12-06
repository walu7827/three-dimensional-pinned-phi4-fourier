import SlabHeat3D.TimeFlight
import SlabHeat3D.WindowShift
namespace SlabHeat3D
open MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1200000
local notation "W(" x ")" => Measure.restrict (volume : Measure ℝ) (Ioc 0 x)
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
variable {ν ℓ T : ℝ}

def lagOffset (s : Bool) (w : ℝ) := if s then w else -w

def lagValue (p : 0<ν) (ℓ : ℝ) (s : Bool) (f : ParityTimeSpace T) (w t : ℝ) :=
  timeFlight p ℓ s w (timeExtend f (t+lagOffset s w))

theorem lag_value_meas (p : 0<ν) (ℓ : ℝ) (s : Bool) (f : ParityTimeSpace T) :
    StronglyMeasurable (Function.uncurry (lagValue p ℓ s f)) := by
  have d : Continuous (lagOffset s) := by
    cases s
    · exact continuous_id'.neg
    · exact continuous_id'
  have c : Continuous (fun q : ℝ × ℝ => q.2 + lagOffset s q.1) := continuous_snd.add (d.comp continuous_fst)
  have v := ((Lp.stronglyMeasurable f).indicator (show MeasurableSet (Ioc 0 T) from measurableSet_Ioc)).comp_measurable
    c.measurable
  have a := (time_flight_cont p ℓ s).comp_stronglyMeasurable
    (continuous_fst.stronglyMeasurable.prodMk v)
  exact a

theorem lag_value_mem (p : 0<ν) (ℓ : ℝ) (s : Bool) (f : ParityTimeSpace T) (w : ℝ) :
    MemLp (lagValue p ℓ s f w) 2 W(T) :=
  ((window_shift_mem f (lagOffset s w)).restrict _).continuousLinearMap_comp (timeFlight p ℓ s w)

def lagSection (p : 0<ν) (ℓ : ℝ) (s : Bool) (f : ParityTimeSpace T) (w : ℝ) :
    ParityTimeSpace T := (lag_value_mem p ℓ s f w).toLp _

theorem lag_section_ae (p : 0<ν) (ℓ : ℝ) (s : Bool) (f : ParityTimeSpace T) (w : ℝ) :
    ⇑(lagSection p ℓ s f w) =ᵐ[W(T)] lagValue p ℓ s f w :=
  (lag_value_mem p ℓ s f w).coeFn_toLp

theorem lag_section_bound (p : 0<ν) (ℓ : ℝ) (s : Bool) (f : ParityTimeSpace T) (w : ℝ) :
    ‖lagSection p ℓ s f w‖ ≤ ‖jointCollision p‖*‖f‖ := by
  have m := (window_shift_mem f (lagOffset s w)).restrict (Ioc 0 T)
  have j := ((memLp_two_iff_integrable_sq_norm m.aestronglyMeasurable).mp m).const_mul
    (‖jointCollision p‖^2)
  apply le_of_sq_le_sq _ (by positivity)
  rw [window_square,mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (window_shift_contract f (lagOffset s w))
    (sq_nonneg _))
  rw [←integral_const_mul]
  have a := Lp.memLp (lagSection p ℓ s f w)
  apply integral_mono_ae ((memLp_two_iff_integrable_sq_norm a.aestronglyMeasurable).mp a) j
  filter_upwards [lag_section_ae p ℓ s f w] with t e
  rw [e,←mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (time_flight_bound p ℓ s w _) _

end
end SlabHeat3D
