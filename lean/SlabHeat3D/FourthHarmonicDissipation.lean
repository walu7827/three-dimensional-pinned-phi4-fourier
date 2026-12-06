import SlabHeat3D.HartreePhysicalDrift
import SlabHeat3D.EnergyTensorAdjoint
import Mathlib.Data.Matrix.Block

namespace SlabHeat3D
open Matrix
open scoped BigOperators Matrix
noncomputable section
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

def energyDriftMatrix (U : Matrix I I ℝ) : Matrix J J ℝ :=
  fromBlocks 0 U (-U) (-diagonal friction)

theorem energy_drift_matrix_action (U : Matrix I I ℝ) (z : J → ℝ) :
    energyDriftMatrix U *ᵥ z=energyLinearDrift U z := by
  rw [energyDriftMatrix,fromBlocks_mulVec]
  funext i; cases i <;> simp [energyLinearDrift,neg_mulVec,mulVec_diagonal,sub_eq_add_neg,Function.comp_def]

def firstCoefficientLeg (B : Matrix J J ℝ) (F : FourSlots J → ℝ) (t : FourSlots J) :=
  (Bᵀ *ᵥ (fun a => F ((a,t.1.2),t.2))) t.1.1

def rotatedCoefficientLeg (B : Matrix J J ℝ) (e : FourSlots J ≃ FourSlots J)
    (F : FourSlots J → ℝ) (t : FourSlots J) :=
  firstCoefficientLeg B (F ∘ e.symm) (e t)

def fourRot2 {X : Type*} := (@rotateFour X).trans rotateFour
def fourRot3 {X : Type*} := (fourRot2 (X:=X)).trans rotateFour

/-- The Kronecker sum on all four covariant coefficient legs, per unit
microscopic time, with both physical face frictions. -/
def fourthHarmonicGenerator (U : Matrix I I ℝ) (F : FourSlots J → ℝ) (t : FourSlots J) :=
  let B := energyDriftMatrix U
  firstCoefficientLeg B F t+rotatedCoefficientLeg B rotateFour F t+
    rotatedCoefficientLeg B fourRot2 F t+rotatedCoefficientLeg B fourRot3 F t

def firstLegFaceCost (F : FourSlots J → ℝ) :=
  ∑ d : J,∑ c : J,∑ b : J,((∑ a : Face M,F ((.inr (left a),b),(c,d))^2)+
    ∑ a : Face M,F ((.inr (right a),b),(c,d))^2)

def fourthFaceCost (F : FourSlots J → ℝ) :=
  firstLegFaceCost F+firstLegFaceCost (F ∘ rotateFour.symm)+
    firstLegFaceCost (F ∘ fourRot2.symm)+firstLegFaceCost (F ∘ fourRot3.symm)

theorem fourth_face_cost_nonneg (F : FourSlots J → ℝ) : 0≤fourthFaceCost F := by
  unfold fourthFaceCost firstLegFaceCost; positivity

variable {ν g ε : ℝ} (hν : 0<ν) (hg : 0≤g) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν hg hε hs

private theorem first_diss (F : FourSlots J → ℝ) :
    (∑ t,F t*firstCoefficientLeg (energyDriftMatrix U) F t)= -firstLegFaceCost F := by
  let B := energyDriftMatrix U
  have e (z : J → ℝ) : z ⬝ᵥ (Bᵀ *ᵥ z)=
      -((∑ a : Face M,z (.inr (left a))^2)+∑ a : Face M,z (.inr (right a))^2) := by
    rw [dotProduct_mulVec,vecMul_transpose,dotProduct_comm,energy_drift_matrix_action]
    exact physical_hartree_drift_dissipation hν hg hε hs z
  unfold firstLegFaceCost
  conv_lhs => simp only [Fintype.sum_prod_type_right]
  simp only [←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro d _
  apply Finset.sum_congr rfl; intro c _
  apply Finset.sum_congr rfl; intro b _
  exact e (fun a => F ((a,b),(c,d)))

/-- Exact fourth-degree coefficient energy loss, without a spectral-gap or
interior-damping assumption. It holds even before restricting to symmetric tensors. -/
theorem physical_fourth_harmonic_dissipation (F : FourSlots J → ℝ) :
    fourthTensorPair F (fourthHarmonicGenerator U F)= -(Nat.factorial 4 : ℝ)*fourthFaceCost F := by
  let B := energyDriftMatrix U
  have rot (e : FourSlots J ≃ FourSlots J) :
      (∑ t,F t*rotatedCoefficientLeg B e F t)= -firstLegFaceCost (F ∘ e.symm) := by
    have h := e.sum_comp (fun t => (F ∘ e.symm) t*firstCoefficientLeg B (F ∘ e.symm) t)
    simp only [Function.comp_apply,Equiv.symm_apply_apply] at h
    exact h.trans (first_diss hν hg hε hs _)
  unfold fourthTensorPair fourthHarmonicGenerator fourthFaceCost
  simp only [mul_add,Finset.sum_add_distrib]
  rw [first_diss hν hg hε hs F,rot rotateFour,rot fourRot2,rot fourRot3]; ring

end
end SlabHeat3D
