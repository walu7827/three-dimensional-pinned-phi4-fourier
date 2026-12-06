import SlabHeat3D.FlightIntegral
namespace SlabHeat3D
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate SchwartzMap FourierTransform Matrix
variable {n M : ℕ} [NeZero M]
local notation "N" => Fin (n+1)
local notation "I" => Complex.I

/-- The factors in R6 (46) indexed from zero. The Fourier transform
at angular frequency ξ is mathlib's transform at ξ/(2π). -/
def angularFlight (P : FlightData n) (j : ℕ) (t r h : ℝ) : ℂ :=
  let A := ∏ l ∈ Finset.range j,
    let θ := waveSign (imageWall P.wall l)*((-1:ℝ)^l*h)
    (-(flightChar θ-1+flightRate P.d P.s h))/(flightChar (-θ)-1+flightRate P.d P.s h)
  (Real.sqrt (packetWidth n):ℂ)*(𝓕 P.g) (packetWidth n*(h-P.k)/(2*π)) /
    ((Real.sqrt 2:ℂ)*bandFrequency P.d h)*A*
    Complex.exp ((((-1:ℝ)^j*h*(r-imageCenter n P.wall P.b j):ℝ):ℂ)*I+
      flightRate P.d P.s h*t)/(2*(π:ℂ))

private theorem angular_product (P : FlightData n) (j : ℕ) (h : ℝ) :
    (∏ l ∈ Finset.range j,
      let θ := waveSign (imageWall P.wall l)*((-1:ℝ)^l*h)
      (-(flightChar θ-1+flightRate P.d P.s h))/(flightChar (-θ)-1+flightRate P.d P.s h))=
      wallAmplitude P.d P.s P.wall h^j := by
  calc
    _ = ∏ _l ∈ Finset.range j,wallAmplitude P.d P.s P.wall h :=
      prod_congr rfl (fun l _ => image_reflection_factor _ _ _ l _)
    _ = _ := by simp

/-- The packet used in the slab equation is exactly the angular integral
in (46), with its original product, phase, width and measure. -/
theorem flight_packet_angular (hn : 0<n) (P : FlightData n) (j : ℕ) (t r : ℝ) :
    flightPacket P j 0 t r=∫ h,angularFlight P j t r h := by
  let c := 2*π/packetWidth n
  have w := packet_width_pos hn
  have cp : 0<c := by unfold c; positivity
  have a (u : ℝ) : flightKernel P j 0 t r u=
      (c:ℂ)*angularFlight P j t r (P.k+c*u) := by
    have f : P.k+c*u=flightAngle P u := by unfold flightAngle c; ring
    have b : packetWidth n*(flightAngle P u-P.k)/(2*π)=u := by
      unfold flightAngle
      field_simp
      ring
    have s : (Real.sqrt (packetWidth n):ℂ)≠0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr w).ne'
    have d : (c:ℂ)*(Real.sqrt (packetWidth n):ℂ)/(2*(π:ℂ))=
        (Real.sqrt (packetWidth n):ℂ)⁻¹ := by
      have e : (Real.sqrt (packetWidth n):ℂ)^2=(packetWidth n:ℂ) := by
        exact_mod_cast Real.sq_sqrt w.le
      unfold c
      push_cast
      rw [←e]
      have hp : (π:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
      field_simp
    rw [f,angularFlight]
    dsimp only
    rw [angular_product P j (flightAngle P u)]
    simp only [b,Complex.exp_add,flightKernel,flightWeight,imagePhase,
      flightChar,pow_zero,←d]
    ring
  unfold flightPacket
  simp_rw [a]
  rw [integral_const_mul,Measure.integral_comp_mul_left
      (fun u => angularFlight P j t r (P.k+u)) c,
    integral_add_left_eq_self,abs_of_pos (inv_pos.mpr cp),Complex.real_smul,Complex.ofReal_inv,
    mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr cp.ne')]

end
end SlabHeat3D
