import SlabHeat3D.Trajectory

namespace SlabHeat3D
open scoped BigOperators
noncomputable section
variable {n M : ℕ} [NeZero M]

private theorem phase_basis_sum (v : Phase n M) :
    (∑ s : Site n M, v.1 s • ((Pi.single s 1,0) : Phase n M)) +
      (∑ s : Site n M, v.2 s • momentumDirection s) = v := by
  classical
  ext i <;> simp [Prod.fst_sum, Prod.snd_sum, momentumDirection, Pi.single_apply, Finset.sum_apply, mul_ite]

theorem fderiv_phase_sum (f : Phase n M → ℝ) (x v : Phase n M) :
    fderiv ℝ f x v = (∑ s, v.1 s * positionD s f x) + ∑ s, v.2 s * momentumD s f x := by
  conv_lhs => rw [← phase_basis_sum v]
  simp only [map_add, map_sum, map_smul, smul_eq_mul, positionD, momentumD]

theorem sum_friction (v : Site n M → ℝ) :
    (∑ s, friction s * v s) = (∑ a, v (left a)) + ∑ a, v (right a) := by
  classical
  have oneFace (j : Fin (n+1)) :
      (∑ s : Site n M, (if s.1 = j then (1:ℝ) else 0) * v s) = ∑ a : Face M, v (j,a) := by
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ k : Fin (n+1), if k = j then ∑ a : Face M, v (k,a) else 0 := by
        apply Finset.sum_congr rfl
        intro k _
        by_cases h : k = j <;> simp [h]
      _ = _ := by simp
  simp only [friction, add_mul, Finset.sum_add_distrib]
  rw [oneFace, oneFace]
  rfl

/-- First-order part from the constructed path, plus exactly one second
momentum derivative for each reservoir coordinate weighted by its temperature. -/
theorem generator_from_slabDrift (ν g ε d : ℝ) (f : Phase n M → ℝ) (x : Phase n M) :
    generator ν g ε d f x = fderiv ℝ f x (slabDrift ν g ε x) +
      ((1+d/2) * (∑ a : Face M, momentumD (left a) (momentumD (left a) f) x) +
       (1-d/2) * (∑ a : Face M, momentumD (right a) (momentumD (right a) f) x)) := by
  rw [fderiv_phase_sum]
  simp only [generator, hamiltonDrift, reservoir, slabDrift, sub_mul, neg_mul,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, mul_assoc]
  rw [sum_friction (fun s => x.2 s * momentumD s f x)]
  unfold energy
  ring

/-- The two second-order weights are one half of the squared *actual* noise
amplitudes in `bathKick`, including at zero bath temperature. -/
theorem generator_from_bath_amplitudes (ν g ε d : ℝ) (hL : 0 ≤ 1+d/2) (hR : 0 ≤ 1-d/2)
    (f : Phase n M → ℝ) (x : Phase n M) :
    generator ν g ε d f x = fderiv ℝ f x (slabDrift ν g ε x) +
      ((Real.sqrt (2*(1+d/2)) ^ 2 / 2) *
        (∑ a : Face M, momentumD (left a) (momentumD (left a) f) x) +
       (Real.sqrt (2*(1-d/2)) ^ 2 / 2) *
        (∑ a : Face M, momentumD (right a) (momentumD (right a) f) x)) := by
  rw [Real.sq_sqrt (mul_nonneg (by norm_num) hL), Real.sq_sqrt (mul_nonneg (by norm_num) hR),
    generator_from_slabDrift]
  ring

end
end SlabHeat3D
