import SlabHeat3D.ThresholdTransferBounds
namespace SlabHeat3D
open Complex Finset
open scoped BigOperators
noncomputable section

theorem weighted_reflection_B_error (a : ℕ → ℂ) (b ρ : ℂ) (hρ : ρ≠0) (hr : ‖ρ‖≤1)
    (R : ℕ) (V : ℕ → ℂ) (hv : ∀ r,r≤R → a r-(ρ+ρ⁻¹)=V r) (C : ℝ)
    (bound : ∀ r,r≤R → ‖scaledTransfer ρ (leftTransfer a b) r‖≤C*(1+r)) :
    ‖ρ^(2*R)*(reflectionB ρ (leftTransfer a b) (R+1)-(b*ρ-ρ^2))‖≤C*weightedLayerMass V (R+1) := by
  let u := leftTransfer a b
  have e := (finite_reflection_amplitudes a b ρ hρ (R+1)).2
  rw [e,sub_sub_cancel_left,mul_neg,norm_neg,mul_sum]
  apply (norm_sum_le _ _).trans; rw [weightedLayerMass,mul_sum]
  apply sum_le_sum; intro r mem
  have h : r≤R := Nat.le_of_lt_succ (mem_range.mp mem)
  have p : (ρ^r)*(ρ⁻¹)^r=1 := by rw [←mul_pow,mul_inv_cancel₀ hρ,one_pow]
  have id : ρ^(2*R)=ρ^r*ρ^r*ρ^(2*(R-r)) := by rw [←pow_add,←pow_add]; congr 1; omega
  change ‖ρ^(2*R)*((a r-(ρ+ρ⁻¹))*u (r+1)*ρ*(ρ⁻¹)^r)‖≤_
  rw [hv r h,show ρ^(2*R)*(V r*u (r+1)*ρ*(ρ⁻¹)^r)=V r*scaledTransfer ρ u r*ρ^(2*(R-r)+1) by
    rw [id,pow_succ]; unfold scaledTransfer; linear_combination (V r*u (r+1)*ρ*ρ^r*ρ^(2*(R-r)))*p]
  rw [norm_mul,norm_mul,norm_pow]
  have keep := mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg ρ) hr : ‖ρ‖^(2*(R-r)+1)≤1) (mul_nonneg (norm_nonneg (V r)) (norm_nonneg (scaledTransfer ρ u r)))
  rw [mul_one] at keep
  nlinarith only [keep,mul_le_mul_of_nonneg_left (bound r h) (norm_nonneg (V r))]

end
end SlabHeat3D
