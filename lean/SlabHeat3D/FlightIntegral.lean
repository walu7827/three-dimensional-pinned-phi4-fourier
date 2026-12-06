import SlabHeat3D.FlightImages
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "I" => Complex.I

/-- R6 (46) in the local real frequency chart. The Fourier transform in
Lean uses cycles. Writing h=k+2πu/w changes √w dh/(2π) to du/√w. -/
structure FlightData (n : ℕ) where
  d : ℝ
  s : Bool
  k : ℝ
  b : ℝ
  g : 𝓢(ℝ, ℂ)

def FlightData.wall (P : FlightData n) := firstWall P.s P.k

def flightAngle (P : FlightData n) (u : ℝ) := P.k+2*π*u/packetWidth n

/-- Order l is the number of time derivatives. Orders zero, one and
two enter the displacement equation. -/
def flightWeight (P : FlightData n) (j l : ℕ) (u : ℝ) : ℂ :=
  (𝓕 P.g) u * ((Real.sqrt (packetWidth n):ℂ)⁻¹ /
    ((Real.sqrt 2:ℂ)*bandFrequency P.d (flightAngle P u)) *
    wallAmplitude P.d P.s P.wall (flightAngle P u)^j *
    flightRate P.d P.s (flightAngle P u)^l)

def flightKernel (P : FlightData n) (j l : ℕ) (t r u : ℝ) :=
  flightWeight P j l u*imagePhase n P.wall P.b j (flightAngle P u) r*
    Complex.exp (flightRate P.d P.s (flightAngle P u)*t)

def flightPacket (P : FlightData n) (j l : ℕ) (t r : ℝ) :=
  ∫ u,flightKernel P j l t r u

variable {P : FlightData n} (hd : 0<P.d)
    (hg : HasCompactSupport (fun u : ℝ => (𝓕 P.g) u))

theorem flight_rate_cont (d : ℝ) (s : Bool) : Continuous (flightRate d s) := by
  unfold flightRate bandFrequency
  fun_prop

theorem flight_angle_cont (P : FlightData n) : Continuous (flightAngle P) := by
  unfold flightAngle
  fun_prop

include hd in
theorem flight_weight_cont (j l : ℕ) : Continuous (flightWeight P j l) := by
  have a := flight_angle_cont P
  have b := (continuous_band_frequency P.d).comp a
  have c := (wall_amplitude_cont hd P.s P.wall).comp a
  have d := (flight_rate_cont P.d P.s).comp a
  have z (u : ℝ) : (Real.sqrt 2:ℂ)*bandFrequency P.d (flightAngle P u)≠0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (band_frequency_pos hd _).ne')
  exact (𝓕 P.g).continuous.mul (((continuous_const.div
    (continuous_const.mul (Complex.continuous_ofReal.comp b)) z).mul (c.pow j)).mul (d.pow l))

include hd hg in
theorem flight_integrable (j l : ℕ) (t r : ℝ) : Integrable (flightKernel P j l t r) := by
  have a := flight_angle_cont P
  have b : Continuous (fun u => imagePhase n P.wall P.b j (flightAngle P u) r) := by
    unfold imagePhase flightChar flightAngle
    fun_prop
  have c := ((flight_rate_cont P.d P.s).comp a).mul (continuous_const (y:=(t:ℂ)))
  apply (((flight_weight_cont hd j l).mul b).mul c.cexp).integrable_of_hasCompactSupport
  apply hg.mono
  intro u hu e
  apply hu
  change (𝓕 P.g) u=0 at e
  simp [flightWeight,e]

theorem flight_kernel_time_norm (P : FlightData n) (j l : ℕ) (t r u : ℝ) :
    ‖flightKernel P j l t r u‖=‖flightKernel P j l 0 r u‖ := by
  have e : ‖Complex.exp (flightRate P.d P.s (flightAngle P u)*t)‖=1 := by
    rw [Complex.norm_exp,flightRate]
    simp
  simp only [flightKernel,norm_mul,e,Complex.ofReal_zero,mul_zero,Complex.exp_zero,norm_one]

theorem flight_kernel_deriv (P : FlightData n) (j l : ℕ) (t r u : ℝ) :
    HasDerivAt (fun a => flightKernel P j l a r u) (flightKernel P j (l+1) t r u) t := by
  have a := (((hasDerivAt_id t).ofReal_comp).const_mul
    (flightRate P.d P.s (flightAngle P u))).cexp
  refine (a.const_mul (flightWeight P j l u*imagePhase n P.wall P.b j (flightAngle P u) r)).congr_deriv ?_
  simp only [flightKernel,flightWeight,pow_succ,id_eq,Complex.ofReal_one]
  ring

include hd hg in
theorem flight_packet_deriv (j l : ℕ) (t r : ℝ) :
    HasDerivAt (fun a => flightPacket P j l a r) (flightPacket P j (l+1) t r) t := by
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun a => flightKernel P j l a r) (F':=fun a => flightKernel P j (l+1) a r)
    (s:=Set.univ) univ_mem
    (Eventually.of_forall fun a => (flight_integrable hd hg j l a r).aestronglyMeasurable)
    (flight_integrable hd hg j l t r) (flight_integrable hd hg j (l+1) t r).aestronglyMeasurable
    (ae_of_all _ fun u a _ => (flight_kernel_time_norm P j (l+1) a r u).le)
    (flight_integrable hd hg j (l+1) 0 r).norm
    (ae_of_all _ fun u a _ => flight_kernel_deriv P j l a r u)).2

end
end SlabHeat3D
