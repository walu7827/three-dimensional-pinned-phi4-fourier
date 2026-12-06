import SlabHeat3D.FourthHarmonicDissipation

namespace SlabHeat3D
open Matrix
open scoped Matrix BigOperators
noncomputable section
variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
local notation "T₄" => FourSlots J → ℝ

private def activeWeight (z y : J → ℝ) (t : FourSlots J) :=
  z t.1.1*y t.1.2*y t.2.1*y t.2.2

private theorem first_eval (B : Matrix J J ℝ) (F : T₄) (y : J → ℝ) :
    fourEvaluation (firstCoefficientLeg B F) y=∑ t,F t*activeWeight (B *ᵥ y) y t := by
  unfold fourEvaluation
  simp only [Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl; intro d _
  apply Finset.sum_congr rfl; intro c _
  apply Finset.sum_congr rfl; intro b _
  let f := fun a : J => F ((a,b),(c,d))
  have h : (Bᵀ *ᵥ f) ⬝ᵥ y=f ⬝ᵥ (B *ᵥ y) := by rw [dotProduct_mulVec,←mulVec_transpose]
  have h' := congrArg (fun u : ℝ => u*y b*y c*y d) h
  unfold dotProduct at h'
  simp only [Finset.sum_mul] at h'
  convert h' using 1 <;> apply Finset.sum_congr rfl <;> intro a _ <;>
    dsimp only [fourWeight,activeWeight,firstCoefficientLeg,f] <;> ring

private theorem leg_eval (B : Matrix J J ℝ) (e : FourSlots J ≃ FourSlots J)
    (hw : ∀ y t,fourWeight y (e t)=fourWeight y t) (F : T₄) (y : J → ℝ) :
    fourEvaluation (rotatedCoefficientLeg B e F) y=∑ t,F t*activeWeight (B *ᵥ y) y (e t) := by
  let f := F ∘ e.symm
  have a := e.sum_comp (fun t => firstCoefficientLeg B f t*fourWeight y t)
  have b := e.sum_comp (fun t => f t*activeWeight (B *ᵥ y) y t)
  simp only [hw] at a
  simp only [f,Function.comp_apply,Equiv.symm_apply_apply] at b
  exact a.trans ((first_eval B f y).trans b.symm)

/-- Acting on quartic coefficients gives the directional derivative of
the evaluated quartic along the actual linear Hartree drift. -/
theorem fourth_harmonic_quartic_action (U : Matrix I I ℝ) (F : T₄) (y : J → ℝ) :
    HasDerivAt (fun s : ℝ => fourEvaluation F (y+s • energyLinearDrift U y))
      (fourEvaluation (fourthHarmonicGenerator U F) y) 0 := by
  let B := energyDriftMatrix U
  let z := B *ᵥ y
  let γ := fun (s : ℝ) (i : J) => y i+s*z i
  have coord (i : J) : HasDerivAt (fun s => γ s i) (z i) 0 := by
    simpa [γ] using (((hasDerivAt_id' (0:ℝ)).mul_const (z i)).const_add (y i))
  have term (t : FourSlots J) : HasDerivAt (fun s => F t*fourWeight (γ s) t)
      (F t*(activeWeight z y t+activeWeight z y (rotateFour t)+activeWeight z y (fourRot2 t)+activeWeight z y (fourRot3 t))) 0 := by
    convert ((((coord t.1.1).mul (coord t.1.2)).mul (coord t.2.1)).mul (coord t.2.2)).const_mul (F t) using 1
    simp only [Pi.mul_apply,γ,zero_mul,add_zero,activeWeight,rotateFour,fourRot2,fourRot3,Equiv.trans_apply,Equiv.coe_fn_mk]; ring
  have hw (y : J → ℝ) (t : FourSlots J) : fourWeight y (rotateFour t)=fourWeight y t := by
    dsimp [fourWeight,rotateFour]; ring
  have h2 (y : J → ℝ) (t : FourSlots J) : fourWeight y (fourRot2 t)=fourWeight y t :=
    (hw y _).trans (hw y _)
  have h3 (y : J → ℝ) (t : FourSlots J) : fourWeight y (fourRot3 t)=fourWeight y t :=
    (hw y _).trans (h2 y _)
  have E : fourEvaluation (fourthHarmonicGenerator U F) y=
      fourEvaluation (firstCoefficientLeg B F) y+fourEvaluation (rotatedCoefficientLeg B rotateFour F) y+
        fourEvaluation (rotatedCoefficientLeg B fourRot2 F) y+fourEvaluation (rotatedCoefficientLeg B fourRot3 F) y := by
    simp only [fourEvaluation,fourthHarmonicGenerator,B,add_mul,Finset.sum_add_distrib]
  rw [E,first_eval,leg_eval B rotateFour hw,leg_eval B fourRot2 h2,leg_eval B fourRot3 h3,
    ←energy_drift_matrix_action]
  simpa only [mul_add,Finset.sum_add_distrib] using (HasDerivAt.fun_sum (u:=Finset.univ) (fun t _ => term t))

end
end SlabHeat3D
