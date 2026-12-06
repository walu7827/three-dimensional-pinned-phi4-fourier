import SlabHeat3D.PhysicalProductLimit
namespace SlabHeat3D
open Finset MeasureTheory Set Filter PacketTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real Topology NNReal ENNReal ComplexConjugate

open Fin.CommRing
open Matrix
open scoped Matrix MatrixOrder
variable {n : ℕ}
local notation "N" => Fin (n+1)
variable {M : ℕ} [NeZero M]
local notation "J" => SlabCoord (Site n M)
local notation "I" => Site n M
local notation "oneSpring" => (by norm_num : (0:ℝ)≤1)
local notation "Mat" => Matrix J J ℂ
variable {A B : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℂ} {G H : ℝ}

theorem matrix_pair_of_action (h : ∀ z,cLength (A *ᵥ z)≤G*cLength z) :
    PairBound A G := by
  intro x y
  have e : cPair A x y=∑ i,x i*(A *ᵥ y) i := by
    simp only [cPair,mulVec,dotProduct,Finset.mul_sum,mul_assoc]
  rw [e]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul]
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
  change cLength x*cLength (A *ᵥ y)≤_
  exact (mul_le_mul_of_nonneg_left (h y) (coeff_nonneg _)).trans_eq (by ring)

theorem matrix_pair_action (p : 0≤G) (h : PairBound A G) (z : J → ℂ) :
    cLength (A *ᵥ z)≤G*cLength z := by
  apply coeff_of_square p
  simpa only [mulVec,dotProduct,cMass,mul_comm (z _)] using
    input_row_mass p (pair_transpose h) z

theorem matrix_pair_mul (p : 0≤G) (q : 0≤H) (a : PairBound A G) (b : PairBound B H) :
    PairBound (A*B) (G*H) := by
  apply matrix_pair_of_action
  intro z
  rw [←mulVec_mulVec,mul_assoc]
  exact (matrix_pair_action p a _).trans (mul_le_mul_of_nonneg_left (matrix_pair_action q b _) p)

theorem matrix_pair_mono (a : PairBound A G) (h : G≤H) : PairBound A H :=
  fun x y => (a x y).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h (coeff_nonneg x)) (coeff_nonneg y))

/-- Right multiplication by the momentum reversal of R5 (39). -/
def reverseColumns (F : Mat) : Mat := fun i j => F i j*(momentumSign j:ℂ)

theorem reverse_columns_pair (a : PairBound A G) : PairBound (reverseColumns A) G := by
  intro x y
  have e : cPair (reverseColumns A) x y=cPair A x (turnEnergy y) := by
    simp only [cPair,reverseColumns,turnEnergy,mul_assoc]
  rw [e]
  simpa only [turn_length] using a x (turnEnergy y)

theorem reverse_columns_distance (A B : Mat) :
    hsDistance (reverseColumns A) (reverseColumns B)=hsDistance A B := by
  have w (j : J) : ‖(momentumSign j:ℂ)‖=1 := by cases j <;> simp [momentumSign]
  simp only [hsDistance,normalizedHSSq,cMass,reverseColumns,←sub_mul,norm_mul,w,mul_one]

end
end SlabHeat3D
