import SlabHeat3D.SingleLegFrame
import SlabHeat3D.ReturnPermutations

namespace SlabHeat3D
open Matrix
open scoped Matrix BigOperators
noncomputable section
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

def positionReading (U A : Matrix I I ℝ) (t : ℝ) (i j : I) :=
  energyPositionRow A i ⬝ᵥ oneCoefficientFlow U t (energyPositionRow A j)

def positionMaximum (U A : Matrix I I ℝ) (t : ℝ) :=
  Finset.univ.sup' Finset.univ_nonempty (fun p : I×I => |positionReading U A t p.1 p.2|)

theorem position_reading_le_maximum (U A : Matrix I I ℝ) (t : ℝ) (i j : I) :
    |positionReading U A t i j|≤positionMaximum U A t :=
  Finset.le_sup' (fun p : I×I => |positionReading U A t p.1 p.2|) (Finset.mem_univ (i,j))

theorem position_maximum_nonneg (U A : Matrix I I ℝ) (t : ℝ) :
    0≤positionMaximum U A t :=
  (abs_nonneg _).trans (position_reading_le_maximum U A t (Classical.arbitrary I) (Classical.arbitrary I))

theorem position_maximum_continuous (U A : Matrix I I ℝ) : Continuous (positionMaximum U A) := by
  apply Continuous.finset_sup'_apply
  intro p _
  have h : Continuous (fun t => oneCoefficientFlow U t (energyPositionRow A p.2)) :=
    continuous_iff_continuousAt.mpr (fun t => (one_coefficient_flow_derivative U _ t).continuousAt)
  unfold positionReading dotProduct
  fun_prop

def quadraticHS (X : Matrix J J ℝ) := Real.sqrt (quadraticCoeffSq X)
theorem quadratic_HS_nonneg (X : Matrix J J ℝ) : 0≤quadraticHS X := Real.sqrt_nonneg _

theorem tested_momentum_mass (X : Matrix J J ℝ) :
    (∑ i,legMass (testedMomentum X i))≤quadraticCoeffSq X := by
  unfold legMass testedMomentum quadraticCoeffSq; rw [Finset.sum_comm]
  apply Finset.sum_le_sum; intro a _; rw [Fintype.sum_sum_type]
  exact le_add_of_nonneg_left (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

theorem tested_momentum_length (X : Matrix J J ℝ) :
    legLength (fun i => legLength (testedMomentum X i))≤quadraticHS X := by
  apply Real.sqrt_le_sqrt; unfold legMass; simp_rw [leg_length_sq]; exact tested_momentum_mass X

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg hε hs
local notation "a₀" => energyPositionRow U⁻¹
local notation "H" => positionReading U U⁻¹

theorem physical_position_row_column {t : ℝ} (ht : 0≤t) (i : I) :
    legMass (H t i)≤(1/ν^2)^2 ∧ legMass (fun j => H t j i)≤(1/ν^2)^2 := by
  let L := 1/ν^2
  have hr := physical_propagated_position_analysis hν hg hε hs (a₀ i) ht
  have hc := physical_position_analysis hν hg hε hs (oneCoefficientFlow U t (a₀ i))
  have b := physical_position_length hν hg hε hs i
  have s := physical_one_coefficient_mass hν hg hε hs (a₀ i) ht
  rw [pow_two]
  exact ⟨hr.trans (mul_le_mul_of_nonneg_left b (by positivity)),hc.trans (mul_le_mul_of_nonneg_left (s.trans b) (by positivity))⟩

theorem physical_position_maximum_bound {t : ℝ} (ht : 0≤t) : positionMaximum U U⁻¹ t≤1/ν^2 := by
  apply Finset.sup'_le; intro p _
  have b := (physical_position_row_column hν hg hε hs ht p.1).1
  have k := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => sq_nonneg (H t p.1 j)) (Finset.mem_univ p.2)
  have s := k.trans b
  exact abs_le_of_sq_le_sq s (by positivity)

theorem physical_mixed_position_lengths (X Y : Matrix J J ℝ) {t : ℝ} (ht : 0≤t) :
    let S := oneCoefficientFlow U t
    let P := fun p : I×I => a₀ p.1 ⬝ᵥ S (testedMomentum Y p.2)
    let Q := fun p : I×I => testedMomentum X p.1 ⬝ᵥ S (a₀ p.2)
    legLength P*legLength Q≤(1/ν^2)*quadraticHS X*quadraticHS Y := by
  intro S P Q
  have p : legMass P≤(1/ν)^2*quadraticCoeffSq Y := by
    rw [show (1/ν)^2=1/ν^2 by ring]
    trans (1/ν^2)*(∑ j,legMass (testedMomentum Y j))
    swap; exact mul_le_mul_of_nonneg_left (tested_momentum_mass Y) (by positivity)
    unfold legMass; rw [Fintype.sum_prod_type_right,Finset.mul_sum]; apply Finset.sum_le_sum; intro j _
    exact (physical_position_analysis hν hg hε hs (S (testedMomentum Y j))).trans
      (mul_le_mul_of_nonneg_left (physical_one_coefficient_mass hν hg hε hs (testedMomentum Y j) ht) (by positivity))
  have q : legMass Q≤(1/ν)^2*quadraticCoeffSq X := by
    rw [show (1/ν)^2=1/ν^2 by ring]
    trans (1/ν^2)*(∑ i,legMass (testedMomentum X i))
    swap; exact mul_le_mul_of_nonneg_left (tested_momentum_mass X) (by positivity)
    unfold legMass; rw [Fintype.sum_prod_type,Finset.mul_sum]; apply Finset.sum_le_sum; intro i _
    exact physical_propagated_position_analysis hν hg hε hs (testedMomentum X i) ht
  have len {f : I×I → ℝ} (V : Matrix J J ℝ) (hh : legMass f≤(1/ν)^2*quadraticCoeffSq V) :
      legLength f≤(1/ν)*quadraticHS V := by
    apply Real.sqrt_le_iff.mpr; refine ⟨mul_nonneg (by positivity) (quadratic_HS_nonneg _),?_⟩
    rwa [mul_pow,show quadraticHS V^2=quadraticCoeffSq V from Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)))]
  apply (mul_le_mul (len Y p) (len X q) (Real.sqrt_nonneg _) (mul_nonneg (by positivity) (quadratic_HS_nonneg _))).trans_eq; ring

end
end SlabHeat3D
