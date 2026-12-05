import SlabHeat3D.FlightIntegral
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "I" => Complex.I

/-- Outward ghost value minus the damped boundary condition. -/
def ghostError (n : ℕ) (v : Bool) (q p : ℝ → ℂ) :=
  q (wallRow n v+waveSign v)-q (wallRow n v)+p (wallRow n v)

variable {P : FlightData n} (hd : 0<P.d)
    (hg : HasCompactSupport (fun u : ℝ => (𝓕 P.g) u))

private theorem rate_sq {d : ℝ} (h : 0<d) (s : Bool) (x : ℝ) :
    flightRate d s x^2= -((d:ℂ)+2-2*Real.cos x) := by
  rw [flightRate,mul_pow,neg_sq,←Complex.ofReal_pow,mul_pow,wave_sign_sq,
    band_frequency_sq h,Complex.I_sq]
  push_cast
  ring

private theorem kernel_order (j l : ℕ) (t r u : ℝ) :
    flightKernel P j l t r u=flightKernel P j 0 t r u*
      flightRate P.d P.s (flightAngle P u)^l := by
  simp only [flightKernel,flightWeight,pow_zero]
  ring

private theorem kernel_shift (j : ℕ) (t r a u : ℝ) :
    flightKernel P j 0 t (r+a) u=flightKernel P j 0 t r u*
      flightChar ((-1)^j*flightAngle P u*a) := by
  rw [flightKernel,image_phase_shift,flightKernel]
  ring

include hd hg in
theorem flight_packet_stencil (j : ℕ) (t r : ℝ) :
    flightPacket P j 2 t r+((P.d:ℂ)+2)*flightPacket P j 0 t r=
      flightPacket P j 0 t (r-1)+flightPacket P j 0 t (r+1) := by
  have h := flight_integrable hd hg j
  unfold flightPacket
  rw [←integral_const_mul,←integral_add (h 2 t r) ((h 0 t r).const_mul _),
    ←integral_add (h 0 t _) (h 0 t _)]
  apply integral_congr_ae
  filter_upwards with u
  rw [kernel_order j 2,rate_sq hd,sub_eq_add_neg r,kernel_shift,kernel_shift,
    ←mul_add,image_phase_pair]
  ring

private def kernelGhost (P : FlightData n) (j : ℕ) (v : Bool) (t u : ℝ) :=
  ghostError n v (fun r => flightKernel P j 0 t r u) (fun r => flightKernel P j 1 t r u)

private theorem kernel_ghost (j : ℕ) (v : Bool) (t u : ℝ) :
    kernelGhost P j v t u=flightKernel P j 0 t (wallRow n v) u*
      (flightChar ((-1:ℝ)^j*waveSign v*flightAngle P u)-1+
        flightRate P.d P.s (flightAngle P u)) := by
  simp only [kernelGhost,ghostError]
  rw [kernel_shift,kernel_order j 1,pow_one,mul_right_comm _ (flightAngle P u) (waveSign v)]
  ring

include hd in
private theorem kernel_pair (j : ℕ) (t u : ℝ) :
    kernelGhost P j (imageWall P.wall j) t u+
      kernelGhost P (j+1) (imageWall P.wall j) t u=0 := by
  have m : flightKernel P (j+1) 0 t (wallRow n (imageWall P.wall j)) u=
      flightKernel P j 0 t (wallRow n (imageWall P.wall j)) u*
        wallAmplitude P.d P.s P.wall (flightAngle P u) := by
    simp only [flightKernel,flightWeight,pow_succ,image_phase_wall]
    ring
  have a : (-1:ℝ)^(j+1)*waveSign (imageWall P.wall j)=waveSign (!P.wall) := by
    rw [pow_succ,mul_right_comm,image_normal_sign,wave_sign_flip,mul_neg_one]
  rw [kernel_ghost,kernel_ghost,a,image_normal_sign,m,mul_assoc,←mul_add]
  exact mul_eq_zero_of_right _ (wall_amplitude_cancel hd _ _ _)

include hd hg in
theorem flight_packet_pair (j : ℕ) (t : ℝ) :
    ghostError n (imageWall P.wall j) (flightPacket P j 0 t) (flightPacket P j 1 t)+
    ghostError n (imageWall P.wall j) (flightPacket P (j+1) 0 t) (flightPacket P (j+1) 1 t)=0 := by
  let v := imageWall P.wall j
  let r := wallRow n v
  have h := flight_integrable hd hg
  have a (i : ℕ) : Integrable (kernelGhost P i v t) volume := ((h i 0 t (r+waveSign v)).sub (h i 0 t r)).add (h i 1 t r)
  have b (i : ℕ) : ghostError n v (flightPacket P i 0 t) (flightPacket P i 1 t)=
      ∫ u,kernelGhost P i v t u := by
    unfold ghostError flightPacket kernelGhost
    unfold ghostError
    rw [←integral_sub (h i 0 t _) (h i 0 t _),←integral_add
      (show Integrable (fun u => flightKernel P i 0 t (r+waveSign v) u-flightKernel P i 0 t r u) volume from
        (h i 0 t _).sub (h i 0 t _)) (h i 1 t r)]
  rw [b,b,←integral_add (a j) (a (j+1))]
  simp only [v,kernel_pair hd,integral_zero]

end
end SlabHeat3D
