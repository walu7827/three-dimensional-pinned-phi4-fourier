import SlabHeat3D.FourRecordLimit
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

abbrev PositionWaves := ℝ × FreeWaves

def positionWaveLaw : Measure PositionWaves := cellLaw.prod freeLaw

instance position_wave_probability : IsProbabilityMeasure positionWaveLaw := by
  unfold positionWaveLaw
  infer_instance

def jointAmplitude (ν ℓ l q : ℝ) (s : FourSigns) (z : PositionWaves) :=
  fourAmplitude ν ℓ l q z.1 z.2 s

def jointPhase (ν : ℝ) (s : FourSigns) (z : PositionWaves) := wavePhase ν z.1 z.2 s

theorem joint_phase_cont (ν : ℝ) (s : FourSigns) : Continuous (jointPhase ν s) :=
  (wave_phase_cont ν 0 s).comp continuous_snd

private theorem joint_slot_measurable {ν : ℝ} (p : 0<ν) (ℓ l q : ℝ) (s : FourSigns) (b : Bool) :
    AEStronglyMeasurable (fun z : PositionWaves => slotSum ν ℓ l q z.1 z.2 s b)
      positionWaveLaw := by
  have a : ∀ᵐ w ∂waveLaw,(fourier 1 w.1).im≠0 :=
    Measure.quasiMeasurePreserving_fst.ae normal_wave_regular
  have t : ∀ᵐ z ∂positionWaveLaw,∀ i,(fourier 1 (closedWaves z.2 i).1).im≠0 :=
    Measure.quasiMeasurePreserving_snd.ae (closed_ae a)
  apply aestronglyMeasurable_fun_sum
  intro i _
  let x := fun z : PositionWaves => (z.1,closedWaves z.2 i)
  let f := fun z => signedLeg ν ℓ l q (x z) (s i) b
  have c : Continuous x := continuous_fst.prodMk ((closed_wave_cont i).comp continuous_snd)
  have h : ∀ᵐ z ∂positionWaveLaw,ContinuousAt f z := by
    filter_upwards [t] with z hz
    exact (continuousAt_const.mul
      (Complex.continuous_ofReal.comp ((dispersion_cont ν).comp c)).continuousAt).mul
      ((face_impact_cont_at p ℓ l q (if b then !(s i) else s i) (x:=x z) (hz i)).comp
        (f:=x) c.continuousAt)
  have v : ContinuousOn f {z | ContinuousAt f z} := fun _ e => e.continuousWithinAt
  have m := v.aestronglyMeasurable (μ:=positionWaveLaw) (measurableSet_of_continuousAt f)
  rw [Measure.restrict_eq_self_of_ae_mem (s:={z | ContinuousAt f z}) h] at m
  exact m

theorem joint_amplitude_measurable {ν : ℝ} (p : 0<ν) (ℓ l q : ℝ) (s : FourSigns) :
    AEStronglyMeasurable (jointAmplitude ν ℓ l q s) positionWaveLaw := by
  unfold jointAmplitude fourAmplitude
  simp only [div_eq_mul_inv]
  have a := joint_slot_measurable p ℓ l q s
  exact ((a false).mul (a true)).mul
    (((inverse_denominator_cont p 0).comp (continuous_snd (X:=ℝ))).aestronglyMeasurable)

end
end SlabHeat3D
