import SlabHeat3D.M4DirLevelCorr

/-!
# M4: one-leg bounds as vector bounds

The kernels `H_r` of the correction `K_c` are bounded on one leg (`HmC_leg_norm`); `corr_leg` needs
`|H_rv|\le G_H|v|` (`vec_of_legOp`).
-/

namespace SlabHeat3D
open Finset Matrix EulerSum Tensor

/-- **A one-leg bound is a vector bound**: `‖A_0Z‖\le G‖Z‖` on `Ten J 1` gives `|Av|\le G|v|`. -/
theorem vec_of_legOp {J : Type*} [Fintype J] [DecidableEq J] {A : Matrix J J ℝ} {G : ℝ}
    (h : ∀ Z : Ten J 1,‖legOp A 0 Z‖ ≤ G*‖Z‖) (v : J → ℝ) :
    ∑ x,(A *ᵥ v) x^2 ≤ G^2*∑ x,v x^2 := by
  set Z : Ten J 1 := WithLp.toLp 2 fun t => v (t 0)
  have hsum : ∀ f : J → ℝ,∑ t : Fin 1 → J,f (t 0)^2=∑ x,f x^2 := fun f =>
    (Equiv.funUnique (Fin 1) J).sum_comp (fun x => f x^2)
  have hZ : ‖Z‖^2=∑ x,v x^2 := by
    rw [EuclideanSpace.norm_eq,Real.sq_sqrt (by positivity)]
    simp only [Z,Real.norm_eq_abs,sq_abs]; exact hsum v
  have hL : ‖legOp A 0 Z‖^2=∑ x,(A *ᵥ v) x^2 := by
    rw [EuclideanSpace.norm_eq,Real.sq_sqrt (by positivity)]
    simp only [Real.norm_eq_abs,sq_abs,legOp_apply,Z]
    have e : ∀ t : Fin 1 → J,(∑ s,A (t 0) s*v ((Function.update t 0 s) 0))=(A *ᵥ v) (t 0) := fun t => by
      simp [mulVec,dotProduct]
    simp only [e]; exact hsum (A *ᵥ v)
  have k := h Z
  have k2 : ‖legOp A 0 Z‖^2 ≤ (G*‖Z‖)^2 := pow_le_pow_left₀ (norm_nonneg _) k 2
  rw [mul_pow,hL,hZ] at k2; exact k2

end SlabHeat3D
