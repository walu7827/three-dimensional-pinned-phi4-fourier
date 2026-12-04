import SlabHeat3D.WholeSlabMassBound
namespace SlabHeat3D
open Complex Finset
open scoped BigOperators
noncomputable section

/-- Away from the unit circle the two-sided slab requires only the
unweighted sum of its mass contrast, even for columns crossing both layers. -/
theorem off_band_transfer_bound (a : ℕ → ℂ) (b ρ : ℂ) (hρ : ρ≠0) {q K : ℝ}
    (hq : 0≤q) (h1 : q<1) (hr : ‖ρ‖≤q) (hK : ‖b*ρ‖≤K) (n : ℕ) (V : ℕ → ℂ)
    (hv : ∀ r,r≤n → a r-(ρ+ρ⁻¹)=V r) (sm : (∑ r ∈ range (n+1),‖V r‖)≤(1-q^2)/2) :
    ∀ j,j≤n+1 → ‖scaledTransfer ρ (leftTransfer a b) j‖≤2*(1+K)/(1-q^2) := by
  let u := leftTransfer a b
  let W := 2*(1+K)/(1-q^2)
  have kp := (norm_nonneg _).trans hK
  have qsq : q^2<1 := (sq_lt_one_iff₀ hq).mpr h1
  have wp : 0<W := div_pos (by positivity) (sub_pos.mpr qsq)
  have we : W*(1-q^2)=2*(1+K) := div_mul_cancel₀ _ (sub_ne_zero.mpr qsq.ne')
  have base : ‖1-b*ρ‖≤1+K := (norm_sub_le _ _).trans (by simpa using add_le_add_left hK 1)
  intro j hj; change ‖scaledTransfer ρ u j‖≤W
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero =>
      simp only [scaledTransfer,pow_zero,zero_add,u,leftTransfer,one_mul,norm_one]
      nlinarith only [we,kp,mul_nonneg wp.le (sq_nonneg q)]
    | succ j =>
      have mass : (∑ r ∈ range (j+1),‖V r‖)≤(1-q^2)/2 :=
        (sum_le_sum_of_subset_of_nonneg (range_mono hj) (fun r _ _ => norm_nonneg (V r))).trans sm
      have amp := (finite_reflection_amplitudes a b ρ hρ (j+1)).1
      have err : ‖reflectionA ρ u (j+1)-(1-b*ρ)‖≤W*((1-q^2)/2) := by
        rw [amp,add_sub_cancel_left]
        apply (norm_sum_le _ _).trans
        apply le_trans _ (mul_le_mul_of_nonneg_left mass wp.le); rw [mul_sum]
        apply sum_le_sum; intro r mem; have lr := mem_range.mp mem
        change ‖(a r-(ρ+ρ⁻¹))*u (r+1)*ρ^(r+1)‖≤_
        rw [hv r (by omega),show V r*u (r+1)*ρ^(r+1)=scaledTransfer ρ u r*V r*ρ by unfold scaledTransfer; rw [pow_succ]; ring,norm_mul,norm_mul]
        apply (mul_le_mul_of_nonneg_left (hr.trans h1.le) (by positivity : 0≤‖scaledTransfer ρ u r‖*‖V r‖)).trans
        rw [mul_one]; exact mul_le_mul_of_nonneg_right (ih r lr (by omega)) (norm_nonneg _)
      have inc : scaledTransfer ρ u (j+1)=ρ^2*scaledTransfer ρ u j+reflectionA ρ u (j+1) := by
        dsimp only [scaledTransfer,reflectionA]; rw [pow_succ]; ring
      rw [inc]; apply (norm_add_le _ _).trans; rw [norm_mul,norm_pow]
      have g := mul_le_mul (pow_le_pow_left₀ (norm_nonneg ρ) hr 2) (ih j (by omega) (by omega)) (norm_nonneg _) (sq_nonneg q)
      nlinarith only [g,norm_le_norm_sub_add (reflectionA ρ u (j+1)) (1-b*ρ),base,err,we]

end
end SlabHeat3D
