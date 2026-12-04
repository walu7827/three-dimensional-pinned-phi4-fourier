import SlabHeat3D.ReflectedAmplitudes
namespace SlabHeat3D
open Complex Finset
open scoped BigOperators
noncomputable section

def weightedLayerMass (V : ℕ → ℂ) (j : ℕ) := ∑ r ∈ range j,(1+(r:ℝ))*‖V r‖
def scaledTransfer (ρ : ℂ) (u : ℕ → ℂ) (j : ℕ) := ρ^j*u (j+1)

theorem weighted_layer_mass_mono (V : ℕ → ℂ) : Monotone (weightedLayerMass V) := by
  apply monotone_nat_of_le_succ; intro j; simp only [weightedLayerMass,sum_range_succ]
  exact le_add_of_nonneg_right (by positivity)

theorem weighted_layer_mass_nonneg (V : ℕ → ℂ) (j : ℕ) : 0≤weightedLayerMass V j :=
  sum_nonneg (fun _ _ => by positivity)

private theorem amplitude_error (a : ℕ → ℂ) (b ρ : ℂ) (hρ : ρ≠0) (hr : ‖ρ‖≤1)
    (j : ℕ) (V : ℕ → ℂ) (hv : ∀ r,r<j → a r-(ρ+ρ⁻¹)=V r) (C : ℝ)
    (bound : ∀ r,r<j → ‖scaledTransfer ρ (leftTransfer a b) r‖≤C*(1+r)) :
    ‖reflectionA ρ (leftTransfer a b) j-(1-b*ρ)‖≤C*weightedLayerMass V j := by
  let u := leftTransfer a b
  have e := (finite_reflection_amplitudes a b ρ hρ j).1
  rw [e,add_sub_cancel_left]
  apply (norm_sum_le _ _).trans; rw [weightedLayerMass,mul_sum]
  apply sum_le_sum; intro r h; have h' := mem_range.mp h
  change ‖(a r-(ρ+ρ⁻¹))*u (r+1)*ρ^(r+1)‖≤_
  rw [hv r h',show V r*u (r+1)*ρ^(r+1)=V r*(scaledTransfer ρ u r)*ρ by unfold scaledTransfer; rw [pow_succ]; ring,norm_mul,norm_mul]
  calc
    _ ≤ (‖V r‖*‖scaledTransfer ρ u r‖)*1 := mul_le_mul_of_nonneg_left hr (by positivity)
    _ ≤ _ := by rw [mul_one]; nlinarith only [mul_le_mul_of_nonneg_left (bound r h') (norm_nonneg (V r))]

/-- Small total first moment suffices for the uniform threshold estimate.
The argument works up to and including the two double characteristic roots. -/
theorem small_layer_transfer (a : ℕ → ℂ) (b ρ : ℂ) (hρ : ρ≠0) (hr : ‖ρ‖≤1)
    (R : ℕ) (V : ℕ → ℂ) (hv : ∀ r,r≤R → a r-(ρ+ρ⁻¹)=V r)
    {K : ℝ} (hk : ‖b*ρ‖≤K) (small : weightedLayerMass V (R+1)≤1/2) :
    let u := leftTransfer a b
    let C := 2*(1+K)
    (∀ j,j≤R+1 → ‖scaledTransfer ρ u j‖≤C*(1+j)) ∧
    (∀ j,j≤R+1 → ‖reflectionA ρ u j-(1-b*ρ)‖≤C*weightedLayerMass V (R+1)) := by
  intro u C
  have k0 := (norm_nonneg _).trans hk
  have c0 : 0≤C := by dsimp only [C]; positivity
  have initial : ‖1-b*ρ‖≤1+K := (norm_sub_le _ _).trans (by simpa using add_le_add_left hk 1)
  have inc (j : ℕ) : scaledTransfer ρ u (j+1)=ρ^2*scaledTransfer ρ u j+reflectionA ρ u (j+1) := by
    dsimp only [scaledTransfer,reflectionA]; rw [pow_succ]; ring
  have W (j : ℕ) (hj : j≤R+1) : ‖scaledTransfer ρ u j‖≤C*(1+j) := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      cases j with
      | zero => simp [scaledTransfer,u,leftTransfer,C]; linarith only [k0]
      | succ j =>
        have jl : j<R+1 := by omega
        have er := amplitude_error a b ρ hρ hr (j+1) V (fun r h => hv r (by omega)) C (fun r h => ih r h (by omega))
        have gap : ‖reflectionA ρ u (j+1)-(1-b*ρ)‖≤C/2 := er.trans (by
          have m := (weighted_layer_mass_mono V hj).trans small
          simpa only [div_eq_mul_inv,one_mul] using mul_le_mul_of_nonneg_left m c0)
        have amp : ‖reflectionA ρ u (j+1)‖≤C := by
          apply (norm_le_norm_sub_add _ (1-b*ρ)).trans
          dsimp only [C] at gap ⊢; linarith only [gap,initial]
        rw [inc]; apply (norm_add_le _ _).trans; rw [norm_mul,norm_pow]
        have rs : ‖ρ‖^2≤1 := by simpa using pow_le_pow_left₀ (norm_nonneg ρ) hr 2
        have keep := mul_le_mul_of_nonneg_right rs (norm_nonneg (scaledTransfer ρ u j))
        rw [one_mul] at keep; push_cast; linarith only [keep,ih j (by omega) (by omega),amp]
  refine ⟨W,?_⟩; intro j hj
  exact (amplitude_error a b ρ hρ hr j V (fun r h => hv r (by omega)) C (fun r h => W r (by omega))).trans
    (mul_le_mul_of_nonneg_left (weighted_layer_mass_mono V hj) c0)

end
end SlabHeat3D
