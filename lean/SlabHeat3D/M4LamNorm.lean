import SlabHeat3D.M4ReadGrade

/-!
# M4: the plain norm of the test through the weighted norm

`slab_gr_weak` reads the test `x` normalized by `‖x‖\le1`, `‖Π_W𝒦^*x‖\le1`, whereas the
read-back test of `WeakTestFor2` is weighted, `‖x‖_-=‖Λ^{-1}x‖` with weights `e^{-cl}`.
`norm_le_lamI`: `‖v‖\le(m+2)e^{c(m+1)}‖v‖_-` for `c\ge0`. Along the sequence `m=m_*`, so
this factor is `e^{O(ck)}` times a power of `\log n`.
-/

namespace SlabHeat3D
open Finset FiniteMin
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M] {ν g ε : ℝ} (hν : 0<ν) (hg : 0 ≤ g) (he : 0 ≤ ε)
local notation "PS" => gibbsPolynomialSpace (n:=n) (M:=M) hν hg he
local notation "GR" => grV (n:=n) (M:=M) hν hg he
local notation "LAMI" => lamInvV (n:=n) (M:=M) hν hg he

/-- `‖v‖\le(m+2)e^{c(m+1)}‖v‖_-`. -/
theorem norm_le_lamI (m : ℕ) {c : ℝ} (hc : 0 ≤ c) (v : PS (2*(m+1))) :
    ‖v‖ ≤ ((m+2:ℕ):ℝ)*Real.exp (c*((m+1:ℕ):ℝ))*‖LAMI m c v‖ := by
  have hv : v=∑ l,GR m l v := by
    have := congrArg (fun T => T v) (grV_sum hν hg he m)
    simpa using this.symm
  calc ‖v‖ = ‖∑ l,GR m l v‖ := by rw [← hv]
    _ ≤ ∑ l,‖GR m l v‖ := norm_sum_le _ _
    _ ≤ ∑ _l : Fin (m+2),Real.exp (c*((m+1:ℕ):ℝ))*‖LAMI m c v‖ := sum_le_sum fun l _ =>
        (grV_le_lamI hν hg he m c l v).trans (mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by exact_mod_cast (Nat.lt_succ_iff.1 l.2)) hc))
          (norm_nonneg _))
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

end
end SlabHeat3D
