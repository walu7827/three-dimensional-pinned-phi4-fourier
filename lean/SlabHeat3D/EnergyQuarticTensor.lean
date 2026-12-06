import SlabHeat3D.HartreeSlab

namespace SlabHeat3D
open Matrix
open scoped Matrix BigOperators
noncomputable section
variable {I : Type*} [Fintype I]

abbrev SlabCoord (I : Type*) := I ⊕ I
abbrev FourSlots (J : Type*) := (J × J) × (J × J)

def rotateFour {J : Type*} : FourSlots J ≃ FourSlots J where
  toFun t := ((t.1.2,t.2.1),(t.2.2,t.1.1))
  invFun t := ((t.2.2,t.1.1),(t.1.2,t.2.1))
  left_inv _ := rfl
  right_inv _ := rfl

def energyPositionRow (A : Matrix I I ℝ) (i : I) : SlabCoord I → ℝ := Sum.elim (A i) (fun _ => 0)

def cubicTensorSlot (A : Matrix I I ℝ) (C : Matrix (SlabCoord I) (SlabCoord I) ℝ)
    (t : FourSlots (SlabCoord I)) :=
  ∑ i,energyPositionRow A i t.1.1*energyPositionRow A i t.1.2*energyPositionRow A i t.2.1*C t.2.2 (.inr i)

/-- Negative twice the normalized symmetrization in the coefficient
convention where the symmetric quadratic evaluates as C[y,y]. -/
def energyR2 (A : Matrix I I ℝ) (C : Matrix (SlabCoord I) (SlabCoord I) ℝ) (t : FourSlots (SlabCoord I)) :=
  -(1/2:ℝ)*(cubicTensorSlot A C t+cubicTensorSlot A C (rotateFour t)+
    cubicTensorSlot A C (rotateFour (rotateFour t))+cubicTensorSlot A C (rotateFour (rotateFour (rotateFour t))))

def fourWeight {J : Type*} (y : J → ℝ) (t : FourSlots J) := y t.1.1*y t.1.2*y t.2.1*y t.2.2

def fourEvaluation {J : Type*} [Fintype J] (F : FourSlots J → ℝ) (y : J → ℝ) :=
  ∑ t,F t*fourWeight y t

private theorem rotated_eval {J : Type*} [Fintype J] (r : FourSlots J → ℝ) (y : J → ℝ) :
    (∑ t,r (rotateFour t)*fourWeight y t)=∑ t,r t*fourWeight y t := by
  have e (t) : fourWeight y t=fourWeight y (rotateFour t) := by simp only [fourWeight,rotateFour,Equiv.coe_fn_mk]; ring
  calc
    _ = ∑ t,r (rotateFour t)*fourWeight y (rotateFour t) := Finset.sum_congr rfl (fun t _ => congrArg (_ * ·) (e t))
    _ = _ := rotateFour.sum_comp (fun t => r t*fourWeight y t)

theorem cubic_tensor_evaluation (A : Matrix I I ℝ) (C : Matrix (SlabCoord I) (SlabCoord I) ℝ)
    (y : SlabCoord I → ℝ) :
    fourEvaluation (cubicTensorSlot A C) y=
      ∑ i,(energyPositionRow A i ⬝ᵥ y)^3*((fun d => C d (.inr i)) ⬝ᵥ y) := by
  unfold fourEvaluation cubicTensorSlot fourWeight
  simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  let p := fun a => energyPositionRow A i a*y a
  let u := fun a => C a (.inr i)*y a
  calc
    _ = ∑ a,p a*(∑ b,p b*(∑ c,p c*(∑ d,u d))) := by
      simp only [Fintype.sum_prod_type,Finset.mul_sum,p,u]
      iterate 4 apply Finset.sum_congr rfl; intro _ _
      ring
    _ = _ := by simp_rw [←Finset.sum_mul]; change (∑ a,p a)*((∑ a,p a)*((∑ a,p a)*(∑ d,u d)))=(∑ a,p a)^3*(∑ d,u d); ring

theorem energy_R2_evaluation (A : Matrix I I ℝ) (C : Matrix (SlabCoord I) (SlabCoord I) ℝ)
    (y : SlabCoord I → ℝ) :
    fourEvaluation (energyR2 A C) y=
      -2*∑ i,(energyPositionRow A i ⬝ᵥ y)^3*((fun d => C d (.inr i)) ⬝ᵥ y) := by
  let r := cubicTensorSlot A C
  have e (t : FourSlots (SlabCoord I)) : energyR2 A C t*fourWeight y t=
      -(1/2:ℝ)*(r t*fourWeight y t+r (rotateFour t)*fourWeight y t+
        r (rotateFour (rotateFour t))*fourWeight y t+r (rotateFour (rotateFour (rotateFour t)))*fourWeight y t) := by
    dsimp only [energyR2,r]; ring
  unfold fourEvaluation; simp_rw [e]; rw [←Finset.mul_sum]
  simp only [Finset.sum_add_distrib]
  rw [rotated_eval (fun t => r (rotateFour (rotateFour t))),rotated_eval (fun t => r (rotateFour t)),rotated_eval r]
  change -(1/2:ℝ)*(_+_+_+fourEvaluation (cubicTensorSlot A C) y)=_
  rw [←cubic_tensor_evaluation]; dsimp only [fourEvaluation,r]; ring

theorem energy_R2_slot_symmetry (A : Matrix I I ℝ) (C : Matrix (SlabCoord I) (SlabCoord I) ℝ)
    (a b c d : SlabCoord I) :
    let R := fun a b c d => energyR2 A C ((a,b),(c,d))
    R a b c d=R b a c d ∧ R a b c d=R a c b d ∧ R a b c d=R a b d c := by
  dsimp only [energyR2,cubicTensorSlot,rotateFour,Equiv.coe_fn_mk]
  simp only [←Finset.sum_add_distrib]
  refine ⟨?_,?_,?_⟩ <;> apply congrArg (-(1/2:ℝ)* ·) <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring

end
end SlabHeat3D
