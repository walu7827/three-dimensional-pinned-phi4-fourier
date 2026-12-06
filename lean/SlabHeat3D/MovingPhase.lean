import SlabHeat3D.MovingAmplitude
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Real Topology NNReal ENNReal ComplexConjugate SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "I" => Complex.I

def flightScale (P : FlightData n) (t : ℝ) : FlightScale :=
  (P.d,(packetWidth n)⁻¹,t/packetWidth n^2)

def flightCenter (P : FlightData n) (j : ℕ) (t : ℝ) :=
  imageCenter n P.wall P.b j+(-1:ℝ)^j*flightSpeed P.d P.s P.k*t

/-- The scaled coordinate includes the reversal of the envelope. -/
def flightOffset (P : FlightData n) (j : ℕ) (t r : ℝ) :=
  ((-1:ℝ)^j*(r-imageCenter n P.wall P.b j)-flightSpeed P.d P.s P.k*t)/packetWidth n

def flightCarrier (P : FlightData n) (j : ℕ) (t r : ℝ) :=
  imagePhase n P.wall P.b j P.k r*Complex.exp (flightRate P.d P.s P.k*t)

theorem flight_offset_abs (P : FlightData n) (j : ℕ) (t r : ℝ) :
    |flightOffset P j t r|=|r-flightCenter P j t|/packetWidth n := by
  have e : ((-1:ℝ)^j)^2=1 := by rw [pow_right_comm]; simp
  have a : (-1:ℝ)^j*(r-imageCenter n P.wall P.b j)-flightSpeed P.d P.s P.k*t=
      (-1:ℝ)^j*(r-flightCenter P j t) := by
    unfold flightCenter
    linear_combination flightSpeed P.d P.s P.k*t*e
  have w : 0≤packetWidth n := by unfold packetWidth; positivity
  rw [flightOffset,a,abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg w]

theorem flight_carrier_norm (P : FlightData n) (j : ℕ) (t r : ℝ) :
    ‖flightCarrier P j t r‖=1 := by
  rw [flightCarrier,norm_mul,imagePhase,flightChar,Complex.norm_exp_ofReal_mul_I,
    Complex.norm_exp,flightRate]
  simp

theorem scaled_angle_eq (P : FlightData n) (t u : ℝ) :
    scaleAngle P.k (flightScale P t) u=flightAngle P u := by
  simp only [scaleAngle,flightScale,flightAngle,div_eq_mul_inv]

private theorem time_char (d : ℝ) (s : Bool) (h t : ℝ) :
    Complex.exp (flightRate d s h*t)=flightChar (-waveSign s*bandFrequency d h*t) := by
  unfold flightRate flightChar
  push_cast
  congr 1
  ring

/-- Split the exact oscillation into carrier, translation and Taylor phase.
The velocity and the carrier use the same board-dependent frequency. -/
theorem moving_phase_eq {P : FlightData n} (hd : 0<P.d) (j : ℕ) (t r u : ℝ) :
    imagePhase n P.wall P.b j (flightAngle P u) r*
      Complex.exp (flightRate P.d P.s (flightAngle P u)*t)=
    flightCarrier P j t r*flightChar (-2*π*u*(-flightOffset P j t r))*
      flightChar ((flightScale P t).2.2*phaseShape P.s P.k (flightScale P t) u) := by
  rw [flightCarrier,time_char,time_char,imagePhase,imagePhase,phaseShape,scaled_angle_eq,
    ←flight_char_add,←flight_char_add,←flight_char_add,←flight_char_add]
  congr 1
  rw [flight_taylor hd P.k (flightAngle P u)]
  simp only [flightScale,flightAngle,flightOffset,flightSpeed,div_eq_mul_inv]
  ring

theorem moving_packet_eq {P : FlightData n} (hd : 0<P.d) (j l : ℕ) (t r : ℝ) :
    flightPacket P j l t r=(Real.sqrt (packetWidth n):ℂ)⁻¹*flightCarrier P j t r*
      𝓕 (movingAmplitude P.g P.s P.k j l (flightScale P t)) (-flightOffset P j t r) := by
  rw [flightPacket,Real.fourier_real_eq_integral_exp_smul,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  rw [flightKernel,mul_assoc,moving_phase_eq hd,flightWeight,smul_eq_mul,movingAmplitude,
    scaled_angle_eq]
  change _=_*(flightChar _*_)
  simp only [flightScale,FlightData.wall]
  ring

end
end SlabHeat3D
