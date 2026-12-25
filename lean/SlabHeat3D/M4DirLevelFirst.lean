import SlabHeat3D.M4DirLevelRetS

/-!
# M4, le:dir-return first line: the boundary weight change in the first line

In `ret_weight_ten` the weight carries `E=δ_bX_h`, `X_h=(B^h)^TB^h`, entering the margin through
`τe_E(1+B_d^2)/2` with `|⟨x,Ez⟩|\le\frac{e_E}2(|x|^2+|z|^2)`. Here `e_E=|δ_b|\,c_B^{2h}` with
`c_B=\mathrm{driftCost}(ν,1)` (`hb_bil`): small with `δ_b`, chosen after `h_b`, and `B_d` depends only on
`ν` (`dT_uniform`), so the first-line margin needs no other order of the parameters.
-/

namespace SlabHeat3D
open Finset Matrix EulerSum
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- **The boundary weight change as a form**: `|⟨x,δ_bX_hz⟩|\le\frac{|δ_b|c_B^{2h}}2(|x|^2+|z|^2)`. -/
theorem hb_bil {n M : ℕ} [NeZero M] {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4) (δb : ℝ) (h : ℕ)
    (x z : SlabCoord (Site n M) → ℝ) :
    |bil (δb • ((((energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ)^h)ᵀ*
      ((energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ)^h)) x z| ≤
      ((|δb| * driftCost ν 1^(2*h))/2)*(∑ w,x w^2+∑ w,z w^2) := by
  set B := (energyDriftMatrix (hartreeEnergyRoot n M hν zero_le_one hε hs))ᵀ
  have hc1 : 0 ≤ driftCost ν 1 := zero_le_one.trans (drift_cost_one zero_le_one)
  have hB : ‖B‖ ≤ driftCost ν 1 := by
    rw [transpose_norm192]
    exact op192 (zero_le_one.trans (drift_cost_one zero_le_one)) (energy_drift_bound hν zero_le_one hε hs)
  have hX : ‖δb • ((B^h)ᵀ*B^h)‖ ≤ |δb| * driftCost ν 1^(2*h) := by
    rw [norm_smul,Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    rw [transpose_norm192]
    have hp : ∀ k : ℕ,‖B^k‖ ≤ driftCost ν 1^k := by
      intro k
      induction k with
      | zero => simp only [pow_zero]; exact opn_one_le
      | succ k ih =>
        rw [pow_succ,pow_succ]
        exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul ih hB (norm_nonneg _) (pow_nonneg hc1 _))
    have := mul_le_mul (hp h) (hp h) (norm_nonneg _) (pow_nonneg hc1 _)
    rw [mul_comm 2 h,pow_mul]
    nlinarith
  refine (opn_bil_gen _ x z).trans ?_
  have h0 : 0 ≤ ∑ w,x w^2+∑ w,z w^2 := by positivity
  exact mul_le_mul_of_nonneg_right (by linarith) h0

end
end SlabHeat3D
