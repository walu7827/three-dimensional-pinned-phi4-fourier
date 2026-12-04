import SlabHeat3D.FourLegFactorization
namespace SlabHeat3D
open Matrix
open scoped Matrix BigOperators
noncomputable section

def threeOneOrbit {J : Type*} (a v : J → ℝ) :=
  tensorFour a a a v+tensorFour a a v a+tensorFour a v a a+tensorFour v a a a

theorem tensor_four_pair {J : Type*} [Fintype J] (a b c d e f g h : J → ℝ) :
    tensorFour a b c d ⬝ᵥ tensorFour e f g h=(a ⬝ᵥ e)*(b ⬝ᵥ f)*(c ⬝ᵥ g)*(d ⬝ᵥ h) := by
  simp only [dotProduct,Fintype.sum_prod_type_right,tensorFour,Finset.sum_mul,Finset.mul_sum]
  iterate 4 apply Finset.sum_congr rfl; intro _ _
  ring

theorem three_one_orbit_pair {J : Type*} [Fintype J] (a v b w : J → ℝ) :
    threeOneOrbit a v ⬝ᵥ threeOneOrbit b w=
      4*((a ⬝ᵥ b)^3*(v ⬝ᵥ w)+3*(a ⬝ᵥ b)^2*(a ⬝ᵥ w)*(v ⬝ᵥ b)) := by
  simp only [threeOneOrbit,add_dotProduct,dotProduct_add,tensor_four_pair]; ring

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
def testedMomentum (X : Matrix J J ℝ) (i : I) := fun d => X d (.inr i)

theorem energy_R2_orbit_sum (A : Matrix I I ℝ) (X : Matrix J J ℝ) :
    energyR2 A X=(-(1/2:ℝ)) • ∑ i,threeOneOrbit (energyPositionRow A i) (testedMomentum X i) := by
  funext t
  simp only [energyR2,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,threeOneOrbit,Pi.add_apply,tensorFour,
    cubicTensorSlot,rotateFour,Equiv.coe_fn_mk,testedMomentum,←Finset.sum_add_distrib]
  congr 1; apply Finset.sum_congr rfl; intro i _; ring

theorem fourth_flow_three_one (U : Matrix I I ℝ) (a v : J → ℝ) (t : ℝ) :
    fourthHarmonicFlow U t (threeOneOrbit a v)=threeOneOrbit (oneCoefficientFlow U t a) (oneCoefficientFlow U t v) := by
  unfold threeOneOrbit
  have add (f g : FourSlots J → ℝ) : fourthHarmonicFlow U t (f+g)=fourthHarmonicFlow U t f+fourthHarmonicFlow U t g :=
    map_add _ _ _
  simp only [add,fourth_flow_tensor_four]

set_option maxHeartbeats 1200000 in
/-- One distinguished slot coincides and three slots cross. All sixteen
terms from the two symmetrizations and the 4! metric are included. -/
theorem physical_fourth_return_permutations (U A : Matrix I I ℝ) (X Y : Matrix J J ℝ) (t : ℝ) :
    let S := oneCoefficientFlow U t
    let a := energyPositionRow A
    let v := testedMomentum X
    let w := testedMomentum Y
    fourthTensorPair (energyR2 A X) (fourthHarmonicFlow U t (energyR2 A Y))=
      24*∑ i,∑ j,((a i ⬝ᵥ S (a j))^3*(v i ⬝ᵥ S (w j))+
        3*(a i ⬝ᵥ S (a j))^2*(a i ⬝ᵥ S (w j))*(v i ⬝ᵥ S (a j))) := by
  intro S a v w
  let E := NormedSpace.exp (t • fourthHarmonicOperator U)
  change (Nat.factorial 4:ℝ)*(energyR2 A X ⬝ᵥ E (energyR2 A Y))=_
  rw [energy_R2_orbit_sum,energy_R2_orbit_sum,map_smul,map_sum,smul_dotProduct,dotProduct_smul]
  simp only [smul_eq_mul,sum_dotProduct]
  simp only [dotProduct_sum]
  have e (j : I) : E (threeOneOrbit (a j) (w j))=threeOneOrbit (S (a j)) (S (w j)) :=
    fourth_flow_three_one U _ _ t
  change (Nat.factorial 4:ℝ)*((-(1/2:ℝ))*((-(1/2:ℝ))*(∑ i,∑ j,threeOneOrbit (a i) (v i) ⬝ᵥ E (threeOneOrbit (a j) (w j)))))=_
  simp_rw [e,three_one_orbit_pair,←Finset.mul_sum]
  norm_num [Nat.factorial]; ring

end
end SlabHeat3D
