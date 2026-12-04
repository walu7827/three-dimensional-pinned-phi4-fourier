import SlabHeat3D.EnergyQuarticTensor
import SlabHeat3D.HartreeEnergyRoot

namespace SlabHeat3D
open Matrix
open scoped BigOperators Matrix
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

def quadraticCoeffSq (C : Matrix (SlabCoord I) (SlabCoord I) ℝ) := ∑ d,∑ a,C d a^2
def quarticCoeffSq {J : Type*} [Fintype J] (F : FourSlots J → ℝ) := ∑ t,F t^2

/-- A bound for the complete three-position-leg insertion; the site
sum stays inside each tensor coefficient until the first norm estimate. -/
theorem cubic_tensor_slot_bound (A : Matrix I I ℝ) {L : ℝ} (hL : 0≤L)
    (hA : ∀ z : I → ℝ,(∑ a,((Aᵀ *ᵥ z) a)^2)≤L*∑ i,z i^2)
    (C : Matrix (SlabCoord I) (SlabCoord I) ℝ) :
    quarticCoeffSq (cubicTensorSlot A C)≤L^3*quadraticCoeffSq C := by
  let r := energyPositionRow A
  have hcol (z : I → ℝ) :
      (∑ a : SlabCoord I,(∑ i,r i a*z i)^2)≤L*∑ i,z i^2 := by
    simpa [r,energyPositionRow,Fintype.sum_sum_type,mulVec,dotProduct] using hA z
  have row (i : I) : (∑ b : SlabCoord I,r i b^2)≤L := by
    simpa [Pi.single_apply,mul_ite] using hcol (Pi.single i (1:ℝ))
  have peel (w : I → ℝ) (hw : ∀ i,0≤w i) :
      (∑ b : SlabCoord I,∑ i,r i b^2*w i)≤L*∑ i,w i := by
    rw [Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_le_sum; intro i _
    rw [←Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (row i) (hw i)
  let F := fun a b c d => cubicTensorSlot A C ((a,b),(c,d))
  have first (b c d : SlabCoord I) : (∑ a,(F a b c d)^2)≤L*∑ i,r i b^2*(r i c^2*C d (.inr i)^2) := by
    have h := hcol (fun i => r i b*(r i c*C d (.inr i)))
    simpa only [F,cubicTensorSlot,r,mul_assoc,mul_pow] using h
  have second (c d : SlabCoord I) : (∑ b,∑ a,(F a b c d)^2)≤L^2*∑ i,r i c^2*C d (.inr i)^2 := by
    apply (Finset.sum_le_sum (fun b _ => first b c d)).trans
    rw [←Finset.mul_sum,pow_two,mul_assoc]
    exact mul_le_mul_of_nonneg_left (peel _ (fun i => mul_nonneg (sq_nonneg _) (sq_nonneg _))) hL
  have third (d : SlabCoord I) : (∑ c,∑ b,∑ a,(F a b c d)^2)≤L^3*∑ i,C d (.inr i)^2 := by
    apply (Finset.sum_le_sum (fun c _ => second c d)).trans
    rw [←Finset.mul_sum,pow_succ L 2,mul_assoc]
    exact mul_le_mul_of_nonneg_left (peel _ (fun i => sq_nonneg _)) (sq_nonneg _)
  unfold quarticCoeffSq
  simp only [Fintype.sum_prod_type_right]
  apply (Finset.sum_le_sum (fun d _ => third d)).trans
  rw [←Finset.mul_sum]; apply mul_le_mul_of_nonneg_left _ (pow_nonneg hL _)
  apply Finset.sum_le_sum; intro d _
  rw [Fintype.sum_sum_type]; exact le_add_of_nonneg_left (Finset.sum_nonneg (fun i _ => sq_nonneg _))

theorem energy_R2_coeff_bound (A : Matrix I I ℝ) {L : ℝ} (hL : 0≤L)
    (hA : ∀ z : I → ℝ,(∑ a,((Aᵀ *ᵥ z) a)^2)≤L*∑ i,z i^2)
    (C : Matrix (SlabCoord I) (SlabCoord I) ℝ) :
    quarticCoeffSq (energyR2 A C)≤4*L^3*quadraticCoeffSq C := by
  let r := cubicTensorSlot A C
  have e (t : FourSlots (SlabCoord I)) : (energyR2 A C t)^2≤
      (r t)^2+(r (rotateFour t))^2+(r (rotateFour (rotateFour t)))^2+
      (r (rotateFour (rotateFour (rotateFour t))))^2 := by
    let a := r t
    let b := r (rotateFour t)
    let c := r (rotateFour (rotateFour t))
    let d := r (rotateFour (rotateFour (rotateFour t)))
    change (-(1/2:ℝ)*(a+b+c+d))^2≤a^2+b^2+c^2+d^2
    nlinarith only [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (a-d),sq_nonneg (b-c),sq_nonneg (b-d),sq_nonneg (c-d)]
  apply (Finset.sum_le_sum (fun t _ => e t)).trans
  simp only [Finset.sum_add_distrib]
  rw [rotateFour.sum_comp (fun t => (r (rotateFour (rotateFour t)))^2),
    rotateFour.sum_comp (fun t => (r (rotateFour t))^2),rotateFour.sum_comp (fun t => (r t)^2)]
  change quarticCoeffSq r+quarticCoeffSq r+quarticCoeffSq r+quarticCoeffSq r≤_
  linarith only [cubic_tensor_slot_bound A hL hA C]

/-- The j! convention on the actual energy coordinates. The squared
operator constant is 48/ν^6, independent of both slab dimensions. -/
theorem physical_R2_factorial_bound {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g)
    (hε : 0≤ε) (hs : 3*ε<ν^4) (C : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) :
    let U := hartreeEnergyRoot n M hν hg hε hs
    (Nat.factorial 4 : ℝ)*quarticCoeffSq (energyR2 U⁻¹ C)≤(48/ν^6)*((Nat.factorial 2 : ℝ)*quadraticCoeffSq C) := by
  intro U
  have inv := (physical_energy_root_inverse (n:=n) (M:=M) hν hg hε hs).2.2
  have h := energy_R2_coeff_bound U⁻¹ (show 0≤1/ν^2 by positivity)
    (fun z => by rw [show U⁻¹ᵀ=U⁻¹ from inv]; exact physical_energy_inverse_root_bound hν hg hε hs z) C
  norm_num [Nat.factorial] at *
  apply (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤24)).trans_eq
  ring

end
end SlabHeat3D
