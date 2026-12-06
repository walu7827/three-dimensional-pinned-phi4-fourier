import SlabHeat3D.Generator

/-! Microscopic energy localization for R1, before passage to a process or a time limit. -/
namespace SlabHeat3D
open scoped ContDiff
noncomputable section
variable {n M : ℕ} [NeZero M]

def energy (ν g ε : ℝ) (x : Phase n M) : ℝ := hamiltonian ν g ε x.1 x.2

theorem smooth_energy (ν g ε : ℝ) : ContDiff ℝ ∞ (energy (n:=n) (M:=M) ν g ε) := by
  unfold energy hamiltonian potential
  fun_prop

theorem momentumD_energy (ν g ε : ℝ) (s : Site n M) (x : Phase n M) :
    momentumD s (energy ν g ε) x = x.2 s := by
  have h := deriv_momentum_slice (smooth_energy ν g ε) x.1 x.2 s (x.2 s)
  simp only [Function.update_eq_self, Prod.mk.eta] at h
  rw [← h]
  simp only [energy, hamiltonian_update]
  convert (((((hasDerivAt_id (x.2 s)).pow 2).div_const 2).add_const _).deriv) using 1
  simp

private theorem momentumD_self (s : Site n M) (x : Phase n M) :
    momentumD s (fun y => y.2 s) x = 1 := by
  have h := deriv_momentum_slice (f:=fun y : Phase n M => y.2 s) (by fun_prop)
    x.1 x.2 s (x.2 s)
  simpa using h.symm

theorem generator_energy (ν g ε d : ℝ) (x : Phase n M) :
    generator ν g ε d (energy ν g ε) x =
      2 * area M - ((∑ a : Face M, x.2 (left a)^2) + ∑ a : Face M, x.2 (right a)^2) := by
  have hD (s : Site n M) : momentumD s (energy ν g ε) = fun y => y.2 s :=
    funext (momentumD_energy ν g ε s)
  have hH : hamiltonDrift ν g ε (energy ν g ε) x = 0 := by
    unfold hamiltonDrift
    simp only [hD]
    change (∑ s, (x.2 s * positionD s (energy ν g ε) x - positionD s (energy ν g ε) x * x.2 s)) = 0
    simp [mul_comm]
  simp only [generator, hH, reservoir, hD, momentumD_self, mul_one, zero_add, ← sq]
  simp [Finset.sum_sub_distrib, area]
  ring

/-- The exponential energy estimate used to localize the finite-time
variation equations in R1 (5). The constant depends on the area. -/
theorem generator_exp_energy_le (ν g ε d θ : ℝ) (hθ : 0 ≤ θ)
    (hL : θ * (1+d/2) ≤ 1) (hR : θ * (1-d/2) ≤ 1) (x : Phase n M) :
    generator ν g ε d (fun y => Real.exp (θ * energy ν g ε y)) x ≤
      2 * area M * θ * Real.exp (θ * energy ν g ε x) := by
  let H := energy (n:=n) (M:=M) ν g ε
  let W := fun y : Phase n M => Real.exp (θ * H y)
  have hH := (smooth_energy (n:=n) (M:=M) ν g ε).differentiable (by simp)
  have hW : Differentiable ℝ W := (hH.const_mul θ).exp
  have dW (y : Phase n M) (v : Phase n M) :
      fderiv ℝ W y v = W y * (θ * fderiv ℝ H y v) := by
    dsimp only [W]
    rw [fderiv_exp ((hH y).const_mul θ), fderiv_const_mul (hH y)]
    rfl
  have dP (s : Site n M) : momentumD s W = fun y => θ * (W y * y.2 s) := by
    funext y
    change fderiv ℝ W y _ = _
    rw [dW]
    change W y * (θ * momentumD s H y) = _
    rw [momentumD_energy]
    ring
  have ddP (s : Site n M) : momentumD s (momentumD s W) x =
      θ * W x * (1 + θ * x.2 s ^ 2) := by
    rw [dP]
    unfold momentumD
    have hp : DifferentiableAt ℝ (fun y : Phase n M => y.2 s) x := by fun_prop
    have hprod : DifferentiableAt ℝ (fun y : Phase n M => W y * y.2 s) x := (hW x).mul hp
    rw [fderiv_const_mul hprod θ, fderiv_fun_mul (hW x) hp]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, smul_eq_mul]
    change θ * (W x * momentumD s (fun y => y.2 s) x + x.2 s * momentumD s W x) = _
    rw [momentumD_self, dP]
    ring
  have hA : hamiltonDrift ν g ε W x = 0 := by
    unfold hamiltonDrift
    apply Finset.sum_eq_zero
    intro s _
    rw [dP]
    change x.2 s * fderiv ℝ W x _ - fderiv ℝ H x _ * (θ * (W x * x.2 s)) = 0
    rw [dW]
    ring
  have bound (T : ℝ) (ht : θ*T ≤ 1) (s : Site n M) : reservoir T s W x ≤ T * θ * W x := by
    unfold reservoir
    rw [ddP, dP]
    have hw : 0 ≤ W x := (Real.exp_pos _).le
    nlinarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr ht) (mul_nonneg hθ hw)) (sq_nonneg (x.2 s))]
  change generator ν g ε d W x ≤ 2 * area M * θ * W x
  unfold generator
  rw [hA, zero_add]
  calc
    _ ≤ (∑ _a : Face M, (1+d/2) * θ * W x) +
          ∑ _a : Face M, (1-d/2) * θ * W x := add_le_add
      (Finset.sum_le_sum (fun a _ => bound _ hL (left a)))
      (Finset.sum_le_sum (fun a _ => bound _ hR (right a)))
    _ = _ := by simp [area]; ring

end
end SlabHeat3D
