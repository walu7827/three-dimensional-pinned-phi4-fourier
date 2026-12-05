import SlabHeat3D.PrescribedTimeTest
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal Matrix SchwartzMap InnerProductSpace ComplexConjugate Interval ContDiff
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1200000
local notation "W(" x ")" => Measure.restrict (volume : Measure ℝ) (Ioc 0 x)
local notation "ρ" => Measure.prod cellLaw waveLaw
local notation "H" => Lp ℂ 2 (cellLaw.prod waveLaw)
variable {ν ℓ T : ℝ}

/-- Each nongrazing wave is outgoing at exactly one of the two faces.
True is the right face, whose bath sign is negative. -/
def exitSide (w : SlabWave) := firstWall true (normalAngle w.1)

def exitPoint (w : SlabWave) : PacketPoint := (if exitSide w then 1 else 0,w)

def exitSpeed (ν : ℝ) (w : SlabWave) :=
  normalTravel (limitingNormalMass ν w.2.1 w.2.2) (normalAngle w.1)

def exitReflection (ν : ℝ) (w : SlabWave) :=
  wallReflectivity (limitingNormalMass ν w.2.1 w.2.2) (normalAngle w.1)

def exitWave (j : ℕ) (w : SlabWave) : SlabWave :=
  ((((-1:ℝ)^j*normalAngle w.1:ℝ):WaveCircle),w.2)

theorem exit_wave_law (j : ℕ) : MeasurePreserving (exitWave j) waveLaw waveLaw := by
  have h : MeasurePreserving (fun w : WaveCircle => (((-1:ℝ)^j*normalAngle w:ℝ):WaveCircle))
      waveHaar waveHaar := by
    rcases neg_one_pow_eq_or ℝ j with e|e
    · simp only [e,one_mul,normal_angle_coe]
      exact MeasurePreserving.id _
    · simp only [e,neg_one_mul,AddCircle.coe_neg,normal_angle_coe]
      unfold waveHaar
      exact Measure.measurePreserving_neg _
  exact h.prod (MeasurePreserving.id (waveHaar.prod waveHaar))

theorem exit_wave_regular : ∀ᵐ w ∂waveLaw, Real.sin (normalAngle w.1)≠0 := by
  have a := Measure.ae_ae_of_ae_prod frequency_regular
  obtain ⟨_,h⟩ := a.exists
  filter_upwards [h] with w hw
  have b := normal_carrier (n:=1) (Fin.last 1) (normalAngle w.1)
  simp only [Fin.val_last,Nat.cast_one,one_mul,normal_angle_coe] at b
  have e := hw.2
  change (fourier 1 w.1).im≠0 at e
  rwa [b,Complex.exp_ofReal_mul_I_im] at e

theorem exit_side_coe (k : ℝ) (y z : WaveCircle) :
    exitSide ((k:WaveCircle),y,z)=firstWall true k := by
  simp only [exitSide,firstWall,(normal_angle_trig k).1]

theorem exit_speed_coe (ν k : ℝ) (y z : WaveCircle) :
    exitSpeed ν ((k:WaveCircle),y,z)=normalTravel (limitingNormalMass ν y z) k := by
  simp only [exitSpeed,normalTravel,bandFrequency,(normal_angle_trig k).1,(normal_angle_trig k).2]

theorem exit_reflection_coe (ν k : ℝ) (y z : WaveCircle) :
    exitReflection ν ((k:WaveCircle),y,z)=wallReflectivity (limitingNormalMass ν y z) k := by
  simp only [exitReflection,wallReflectivity,bandFrequency,(normal_angle_trig k).1,
    (normal_angle_trig k).2]

end
end SlabHeat3D
