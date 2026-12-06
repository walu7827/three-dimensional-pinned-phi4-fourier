import SlabHeat3D.SlabAdjoint
import SlabHeat3D.ReturnGeometry
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Real Topology NNReal ENNReal ComplexConjugate SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "I" => Complex.I

/-- At the centre keep the scalar phase as well as all complex wall factors. -/
def legAmplitude (P : FlightData n) (j : ℕ) (t : ℝ) :=
  wallAmplitude P.d P.s P.wall P.k^j*flightCarrier P j t (flightCenter P j t)

theorem leg_amplitude_norm (P : FlightData n) (j : ℕ) (t : ℝ) :
    ‖legAmplitude P j t‖=‖wallAmplitude P.d P.s P.wall P.k^j‖ := by
  rw [legAmplitude,norm_mul,flight_carrier_norm,mul_one]

private theorem recenter_phase (P : FlightData n) (j : ℕ) (t : ℝ) (r : N) :
    flightCarrier P j t r.val=flightCarrier P j t (flightCenter P j t)*
      Complex.exp (((r.val:ℂ)-(returnFlight P j t).b)*(returnFlight P j t).k*I) := by
  have e := image_phase_shift n P.wall P.b j P.k (flightCenter P j t)
    ((r.val:ℝ)-flightCenter P j t)
  rw [show flightCenter P j t+((r.val:ℝ)-flightCenter P j t)=r.val by ring] at e
  rw [flightCarrier,e,flightCarrier,flightChar]
  simp only [returnFlight,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_natCast]
  rw [mul_comm (((r.val:ℂ)-↑(flightCenter P j t)))]
  ring

private theorem turn_polar (p : Face M) (s : Bool) (v : N → ℂ) :
    turnEnergy (polarLift p s v)=polarLift p (!s) v := by
  funext i
  cases i <;> cases s <;>
    simp [turnEnergy,momentumSign,polarLift,energyPolar,packetMomentum,neg_div]

/-- R6 (49). Momentum reversal changes the polarization and leaves
the spatial wave unchanged. Rebase the phase at the actual moving centre. -/
theorem turn_reflected_packet (P : FlightData n) (p : Face M) (j : ℕ) (t : ℝ) :
    turnEnergy (reflectedEnergy P p j t)=
      legAmplitude P j t • flightInput (returnFlight P j t) p := by
  rw [reflectedEnergy,turn_smul,turn_polar,flightInput]
  funext i
  simp only [Pi.smul_apply,smul_eq_mul,polarLift,reflectedProfile,legAmplitude,openPacket,
    layerSample,recenter_phase]
  simp only [returnFlight,return_envelope_apply,mul_div_assoc]
  ring

theorem flight_input_length (P : FlightData n) (p : Face M) :
    cLength (flightInput P p)=cLength (openPacket P.g n P.b) := by
  rw [flightInput,polar_lift_length]
  unfold cLength cMass
  congr 1
  apply sum_congr rfl
  intro r _
  have e : ‖Complex.exp (((r.val:ℂ)-P.b)*P.k*I)‖=1 := by
    simpa only [Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_natCast] using
      Complex.norm_exp_ofReal_mul_I (((r.val:ℝ)-P.b)*P.k)
  rw [norm_mul,e,mul_one]

end
end SlabHeat3D
