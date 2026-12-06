import SlabHeat3D.EnergyQuarticTensor

namespace SlabHeat3D
open Matrix
open scoped BigOperators Matrix
noncomputable section
variable {I : Type*} [Fintype I]
local notation "J" => SlabCoord I

def quadraticTensorPair (C D : Matrix J J ℝ) := (Nat.factorial 2 : ℝ)*∑ a,∑ b,C a b*D a b
def fourthTensorPair (F V : FourSlots J → ℝ) := (Nat.factorial 4 : ℝ)*∑ t,F t*V t

def threePositionContraction (A : Matrix I I ℝ) (F : FourSlots J → ℝ) (d : J) (i : I) :=
  ∑ a,∑ b,∑ c,energyPositionRow A i a*energyPositionRow A i b*energyPositionRow A i c*F ((a,b),(c,d))

def momentumColumnReturn (A : Matrix I I ℝ) (F : FourSlots J → ℝ) : Matrix J J ℝ :=
  fun d => Sum.elim (fun _ => 0) (threePositionContraction A F d)

/-- The factor -12 symmetrizes the two output slots with the 4!/2!
tensor metric ratio already included. -/
def energyR2Adjoint (A : Matrix I I ℝ) (F : FourSlots J → ℝ) : Matrix J J ℝ :=
  fun a b => -12*(momentumColumnReturn A F a b+momentumColumnReturn A F b a)

theorem energy_R2_adjoint_symmetric (A : Matrix I I ℝ) (F : FourSlots J → ℝ) (a b : J) :
    energyR2Adjoint A F a b=energyR2Adjoint A F b a := by unfold energyR2Adjoint; rw [add_comm]

private theorem raw_duality (A : Matrix I I ℝ) (C : Matrix J J ℝ) (F : FourSlots J → ℝ) :
    (∑ t,cubicTensorSlot A C t*F t)=∑ d,∑ b,C d b*momentumColumnReturn A F d b := by
  have cols (d : J) : (∑ b,C d b*momentumColumnReturn A F d b)=∑ i,C d (.inr i)*threePositionContraction A F d i := by
    rw [Fintype.sum_sum_type]; simp [momentumColumnReturn]
  simp_rw [cols]
  unfold cubicTensorSlot
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  -- Group the momentum column before the three position coordinates.
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  simp only [Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl; intro d _
  unfold threePositionContraction
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (f:=fun a b : J => ∑ c,C d (.inr i)*(energyPositionRow A i a*energyPositionRow A i b*energyPositionRow A i c*F ((a,b),(c,d))))]
  -- Reverse (a,b,c) to (c,b,a) by regrouping the finite sums.
  calc
    _ = ∑ c,∑ b,∑ a,C d (.inr i)*(energyPositionRow A i a*energyPositionRow A i b*energyPositionRow A i c*F ((a,b),(c,d))) := by
      iterate 3 apply Finset.sum_congr rfl; intro _ _
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro b _; rw [Finset.sum_comm]

/-- The tensor adjoint required inside the return matrix. Cyclic
invariance is enough on the four-slot input, so in particular this
holds for every symmetric tensor. The pairing weights are 2! and 4!. -/
theorem physical_R2_tensor_adjoint (A : Matrix I I ℝ) (C : Matrix J J ℝ) (F : FourSlots J → ℝ)
    (hc : ∀ a b,C a b=C b a) (hf : ∀ t,F (rotateFour t)=F t) :
    fourthTensorPair (energyR2 A C) F=quadraticTensorPair C (energyR2Adjoint A F) := by
  let r := cubicTensorSlot A C
  let d := momentumColumnReturn A F
  have rot (s : FourSlots J → ℝ) : (∑ t,s (rotateFour t)*F t)=∑ t,s t*F t := by
    exact (Finset.sum_congr rfl (fun t _ => congrArg (s (rotateFour t)* ·) (hf t).symm)).trans
      (rotateFour.sum_comp (fun t => s t*F t))
  have sym : (∑ a,∑ b,C a b*d b a)=∑ a,∑ b,C a b*d a b := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _; rw [hc b a]
  have er (t : FourSlots J) : energyR2 A C t*F t= -(1/2:ℝ)*(r t*F t+r (rotateFour t)*F t+
      r (rotateFour (rotateFour t))*F t+r (rotateFour (rotateFour (rotateFour t)))*F t) := by
    dsimp only [energyR2,r]; ring
  have ed (a b : J) : C a b*energyR2Adjoint A F a b=(-12:ℝ)*(C a b*d a b+C a b*d b a) := by
    dsimp only [d,energyR2Adjoint]; ring
  unfold fourthTensorPair quadraticTensorPair
  simp_rw [er,ed,←Finset.mul_sum,Finset.sum_add_distrib]
  rw [rot (fun t => r (rotateFour (rotateFour t))),rot (fun t => r (rotateFour t)),rot r,sym,
    show (∑ t,r t*F t)=∑ a,∑ b,C a b*d a b from raw_duality A C F]
  norm_num [Nat.factorial]; ring

end
end SlabHeat3D
