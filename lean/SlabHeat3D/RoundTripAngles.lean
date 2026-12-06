import SlabHeat3D.HartreeCircleReading
namespace SlabHeat3D
open Complex Filter MeasureTheory Set
open scoped Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem upper_root_exp (θ : ℝ) : upperRoot θ=Complex.exp ((θ:ℂ)*I) := by
  rw [Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]
  apply Complex.ext <;> simp [upperRoot,-Complex.ofReal_cos,-Complex.ofReal_sin]

theorem angular_phase (L : ℕ) (θ y t : ℝ) :
    Complex.exp (verticalPoint 0 y*t)*upperRoot θ^L=
      Complex.exp (I*((L:ℂ)*θ+(y:ℂ)*t)) := by
  rw [upper_root_exp,←Complex.exp_nat_mul,←Complex.exp_add,vertical_point_parts,Complex.ofReal_zero]
  congr 1; ring

theorem angular_root_factor (θ : ℝ) :
    (lowerRoot θ-upperRoot θ)*upperRoot θ=1-upperRoot θ^2 := by
  rw [sub_mul,mul_comm (lowerRoot θ), (rim_sum_product θ).2,sq]

variable {n M : ℕ} [NeZero M] {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)

def roundTripLength (i j : Fin (n+1)) (p : ℕ) :=
  max i.val j.val-min i.val j.val+2*n*p

/-- This coefficient still contains both transfer columns. Further phase
separation is needed before claiming derivative bounds independent of n. -/
def roundTripCoefficient (k : Face M) (i j : Fin (n+1)) (p : ℕ) (z ρ : ℂ) :=
  let u := slabTransfer hν hε hs n M k z
  let A := slabFaceA hν hε hs n M k z ρ
  let B := slabFaceB hν hε hs n M k z ρ
  (1-ρ^2)^2*scaledTransfer ρ u (min i.val j.val)*
    scaledTransfer ρ u (n-max i.val j.val)/A^2*((B/A)^2)^p

/-- Exact cancellation in the full finite kernel. This polynomial identity
also holds at the double roots, where cancelling by division would fail. -/
theorem angular_round_trip_sum (k : Face M) (i j : Fin (n+1)) (J : ℕ) (z : ℂ) (θ : ℝ) :
    (lowerRoot θ-upperRoot θ)*finiteMirrorGreen hν hε hs n M k z (upperRoot θ) i j J=
      ∑ p ∈ Finset.range J,upperRoot θ^roundTripLength i j p*
        roundTripCoefficient hν hε hs k i j p z (upperRoot θ) := by
  unfold finiteMirrorGreen
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro p _
  unfold slabNumerator slabRoundTrip roundTripLength roundTripCoefficient
  dsimp only
  rw [mul_pow _ _ p,pow_add,←pow_mul (upperRoot θ) (2*n) p]
  have e := angular_root_factor θ
  simp only [div_eq_mul_inv]
  linear_combination
    (1-upperRoot θ^2)*upperRoot θ^(max i.val j.val-min i.val j.val)*
    scaledTransfer (upperRoot θ) (slabTransfer hν hε hs n M k z) (min i.val j.val)*
    scaledTransfer (upperRoot θ) (slabTransfer hν hε hs n M k z) (n-max i.val j.val)*
    ((slabFaceA hν hε hs n M k z (upperRoot θ))^2)⁻¹*
    ((slabFaceB hν hε hs n M k z (upperRoot θ)*(slabFaceA hν hε hs n M k z (upperRoot θ))⁻¹)^2)^p*
    upperRoot θ^(2*n*p) * e

def roundTripAngularSum (k : Face M) (i j : Fin (n+1)) (J : ℕ) (t θ ω y : ℝ) :=
  ∑ p ∈ Finset.range J,Complex.exp (I*((roundTripLength i j p:ℂ)*θ+(y:ℂ)*t))*
    roundTripCoefficient hν hε hs k i j p (verticalPoint 0 y) (upperRoot θ)/(2*(ω:ℂ)^2)

theorem physical_round_trip_angles (k : Face M) (i j : Fin (n+1)) (J : ℕ) (t θ : ℝ) :
    let ω := bandFrequency (slabBulkMass hν hε hs n M k) θ
    modeCircleDensity hν hε hs k i j J t θ=
      roundTripAngularSum hν hε hs k i j J t θ ω ω+
      roundTripAngularSum hν hε hs k i j J t θ ω (-ω) := by
  intro ω
  have one (y : ℝ) :
      angularTerm (fun v ρ => finiteMirrorGreen hν hε hs n M k (verticalPoint 0 v) ρ i j J) t ω y θ=
        roundTripAngularSum hν hε hs k i j J t θ ω y := by
    unfold angularTerm roundTripAngularSum
    rw [angular_round_trip_sum,Finset.mul_sum,Finset.sum_div]
    apply Finset.sum_congr rfl; intro p _
    rw [←mul_assoc,angular_phase]
  exact congrArg₂ (·+·) (one ω) (one (-ω))

end
end SlabHeat3D
