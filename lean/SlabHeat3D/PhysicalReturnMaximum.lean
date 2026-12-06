import SlabHeat3D.PositionReturnKernel
import SlabHeat3D.ReturnEntryEstimate
namespace SlabHeat3D
open Matrix MeasureTheory
open scoped Matrix BigOperators Interval
noncomputable section
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

def quadraticTensorNorm (X : Matrix J J ℝ) := Real.sqrt ((Nat.factorial 2 : ℝ)*quadraticCoeffSq X)
private theorem norm_product (X Y : Matrix J J ℝ) :
    quadraticTensorNorm X*quadraticTensorNorm Y=2*(quadraticHS X*quadraticHS Y) := by
  simp only [quadraticTensorNorm,Real.sqrt_mul (Nat.cast_nonneg _)]
  rw [show (Nat.factorial 2 : ℝ)=2 by norm_num [Nat.factorial] ]
  calc
    _ = Real.sqrt 2^2*(quadraticHS X*quadraticHS Y) := by unfold quadraticHS; ring
    _ = _ := by rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg hε hs
local notation "a₀" => energyPositionRow U⁻¹
local notation "H" => positionReading U U⁻¹
local notation "m₀" => positionMaximum U U⁻¹

/-- The full finite-slab force pairing is bounded by the actual maximum
position covariance; all tested coefficients may vary with the slab. -/
theorem physical_fourth_covariance_bound (X Y : Matrix J J ℝ) {t : ℝ} (ht : 0≤t) :
    |fourthTensorPair (energyR2 U⁻¹ X) (fourthHarmonicFlow U t (energyR2 U⁻¹ Y))|≤
      ((48/ν^4)*(quadraticTensorNorm X*quadraticTensorNorm Y))*m₀ t := by
  let S := oneCoefficientFlow U t
  let v := testedMomentum X
  let w := testedMomentum Y
  let P := fun i j => a₀ i ⬝ᵥ S (w j)
  let Q := fun i j => v i ⬝ᵥ S (a₀ j)
  let Z := fun i j => v i ⬝ᵥ S (w j)
  have hz (i j : I) : |Z i j|≤legLength (v i)*legLength (w j) :=
    (abs_leg_dot_le _ _).trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (physical_one_coefficient_mass hν hg hε hs (w j) ht)) (Real.sqrt_nonneg _))
  have b := return_entry_estimate (H t) P Q Z (fun i => legLength (v i)) (fun j => legLength (w j))
    (L:=1/ν^2) (m:=m₀ t) (A:=quadraticHS X) (B:=quadraticHS Y) (by positivity)
    (position_maximum_nonneg _ _ _) (quadratic_HS_nonneg X) (position_reading_le_maximum _ _ t)
    (fun i j => (position_reading_le_maximum _ _ t i j).trans (physical_position_maximum_bound hν hg hε hs ht))
    (fun i => (physical_position_row_column hν hg hε hs ht i).1)
    (fun j => (physical_position_row_column hν hg hε hs ht j).2)
    hz (tested_momentum_length X) (tested_momentum_length Y) (physical_mixed_position_lengths hν hg hε hs X Y ht)
  rw [physical_fourth_return_permutations,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤24),norm_product]
  apply (mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ)≤24)).trans_eq
  ring

/-- Integrated on the original microscopic time window [0,n], without
assuming any decay, aspect ratio, spectral gap or sign of the return. -/
theorem physical_return_integrated_covariance (X Y : Matrix J J ℝ) (hx : ∀ a b,X a b=X b a) :
    |quadraticTensorPair X (physicalFourthReturn hν hg hε hs Y)|≤
      ((48/ν^4)*(quadraticTensorNorm X*quadraticTensorNorm Y))*(∫ t in (0:ℝ)..(n:ℝ),m₀ t) := by
  let c := (48/ν^4)*(quadraticTensorNorm X*quadraticTensorNorm Y)
  let f := fun t => fourthTensorPair (energyR2 U⁻¹ X) (fourthHarmonicFlow U t (energyR2 U⁻¹ Y))
  have hn : (0:ℝ)≤n := Nat.cast_nonneg _
  have flow : Continuous (fun t => fourthHarmonicFlow U t (energyR2 U⁻¹ Y)) :=
    continuous_iff_continuousAt.mpr (fun t => (fourth_harmonic_flow_derivative U _ t).continuousAt)
  have cf : Continuous f := by unfold f fourthTensorPair; fun_prop
  rw [physical_fourth_return_pairing hν hg hε hs X Y hx,←intervalIntegral.integral_const_mul]
  apply (intervalIntegral.abs_integral_le_integral_abs hn).trans
  exact intervalIntegral.integral_mono_on hn (cf.abs.intervalIntegrable _ _)
    ((continuous_const.mul (position_maximum_continuous U U⁻¹)).intervalIntegrable _ _)
    (fun t ht => physical_fourth_covariance_bound hν hg hε hs X Y ht.1)

end
end SlabHeat3D
