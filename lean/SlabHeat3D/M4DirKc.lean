import SlabHeat3D.M4DirLevelK

/-!
# M4, pr:dir-energy: the second-line correction `K_c` of the weight

The corrected weight `S_n=S_s+\frac1n\mathrm{sym}K_c` (`dir_transport_tenC`) uses
`K_c(t)=c_0\sum_rP_{φ_r(t)}H_r` with position factors `φ_r` (products of `phiW`) and fixed bounded matrices
`H_r` (the commutator kernels of the second line). This file gives its entrywise time derivative
`K_c'=c_0\sum_rP_{∂_tφ_r}H_r` (`kc_deriv`) and the operator-norm bounds used in `dir_transport_tenC`
(`|y^TK_cy|\le κ|y|^2`) and in `level_hK` (`|y^T\mathrm{sym}K_c'y|\le κ'|y|^2`) (`kc_bil_le`).
-/

namespace SlabHeat3D
open Finset Matrix Tensor EulerSum
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]

/-- **The position multiplier is differentiable in time entrywise.** -/
theorem ed_posJ {g : ℝ → ℝ → ℝ} {g' : ℝ → ℝ} {t : ℝ} (hg : ∀ x,HasDerivAt (fun t => g t x) (g' x) t) :
    EDeriv (fun t => posJ (n:=n) (M:=M) (g t)) (posJ g') t := by
  intro a b
  simp only [posJ_diag,diagonal_apply]
  split_ifs
  · exact hg _
  · exact hasDerivAt_const t 0

/-- **The derivative of the correction**: `K_c'=c_0\sum_rP_{∂_tφ_r}H_r`. -/
theorem kc_deriv {κ : Type*} [Fintype κ] {φ : κ → ℝ → ℝ → ℝ} {φ' : κ → ℝ → ℝ} {t : ℝ}
    (hφ : ∀ r x,HasDerivAt (fun t => φ r t x) (φ' r x) t)
    (H : κ → Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) (c0 : ℝ) :
    EDeriv (fun t => c0 • ∑ r,posJ (n:=n) (M:=M) (φ r t)*H r) (c0 • ∑ r,posJ (φ' r)*H r) t :=
  ed_smul c0 (ed_sum univ fun r _ => ed_mul_right (H r) (ed_posJ (hφ r)))

theorem bil_abs_le_opn (A : Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ) (y : SlabCoord (Site n M) → ℝ) :
    |bil A y y| ≤ ‖A‖*∑ x,y x^2 := by
  have h := pair_le A y y
  have e : bil A y y=∑ x,∑ z,y x*A x z*y z := rfl
  rw [e]
  refine h.trans (le_of_eq ?_)
  rw [mul_assoc,Real.mul_self_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]

/-- **The norm of the correction**: with `|g_r|\le G` on `[0,1]` and `‖H_r‖\le G_H`,
`|y^T(c_0\sum_rP_{g_r}H_r)y|\le|c_0||κ|GG_H|y|^2`, and the same for the symmetric part. -/
theorem kc_bil_le {κ : Type*} [Fintype κ] {g : κ → ℝ → ℝ} {G GH : ℝ} (hG : 0 ≤ G)
    (hg : ∀ r,∀ x ∈ Set.Icc (0:ℝ) 1,|g r x| ≤ G)
    {H : κ → Matrix (SlabCoord (Site n M)) (SlabCoord (Site n M)) ℝ} (hH : ∀ r,‖H r‖ ≤ GH) (c0 : ℝ)
    (y : SlabCoord (Site n M) → ℝ) :
    |bil (c0 • ∑ r,posJ (n:=n) (M:=M) (g r)*H r) y y| ≤ |c0| *(Fintype.card κ*(G*GH))*∑ x,y x^2 ∧
    |bil (symP (c0 • ∑ r,posJ (n:=n) (M:=M) (g r)*H r)) y y| ≤ |c0| *(Fintype.card κ*(G*GH))*∑ x,y x^2 := by
  set K := c0 • ∑ r,posJ (n:=n) (M:=M) (g r)*H r
  have hK : ‖K‖ ≤ |c0| *(Fintype.card κ*(G*GH)) := by
    simp only [K]
    rw [norm_smul,Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine (norm_sum_le _ _).trans ?_
    have : ∀ r,‖posJ (n:=n) (M:=M) (g r)*H r‖ ≤ G*GH := fun r =>
      (norm_mul_le _ _).trans (mul_le_mul (posJ_norm_le hG (hg r)) (hH r) (norm_nonneg _) hG)
    refine (sum_le_sum fun r _ => this r).trans (le_of_eq ?_)
    rw [sum_const,card_univ,nsmul_eq_mul]
  have hs : bil (symP K) y y=bil K y y := by
    unfold symP; exact bil_symm_part K y
  have h1 := (bil_abs_le_opn K y).trans (mul_le_mul_of_nonneg_right hK (sum_nonneg fun _ _ => sq_nonneg _))
  exact ⟨h1,by rw [hs]; exact h1⟩

variable {ι : Type}

/-- The time derivative of the position factors `phiW`: `0` and `τ` times the cut factors of `[∂_tb]`. -/
def phiWt (τ T1 : ℝ) (S : Finset ι) (c d : ι → ℝ × ℝ → ℝ) (t : ℝ) : Option ({i // i ∈ S} × Bool) → ℝ → ℝ
  | none => fun _ => 0
  | some p => fun y => τ*gB S (fun i => cT T1 (c i)) (fun i => cT T1 (d i)) t p y

/-- **`∂_tφ` away from the corner `T_1`.** -/
theorem phiW_tderiv (τ : ℝ) (S : Finset ι) {T1 : ℝ} {c d : ι → ℝ × ℝ → ℝ}
    (hc : ∀ i,PieceSmooth T1 (c i) ∧ PieceSmooth T1 (d i)) {t : ℝ} (ht : t ≠ T1) (r : Option ({i // i ∈ S} × Bool))
    (y : ℝ) : HasDerivAt (fun t => phiW τ S c d t r y) (phiWt τ T1 S c d t r y) t := by
  rcases r with _|⟨q,b⟩
  · exact hasDerivAt_const t 1
  · cases b
    · simp only [phiW,phiWt,gB,clampF,Bool.false_eq_true,if_false,one_mul]
      exact (cT_deriv (hc q.1).1 ht _).const_mul τ
    · simp only [phiW,phiWt,gB,clampF,if_true,one_mul]
      exact (cT_deriv (hc q.1).2 ht _).const_mul τ

/-- **`∂_t` of the triple products `φ_{r_0}φ_{r_1}φ_{r_2}`.** -/
theorem phi3_tderiv (τ : ℝ) (S : Finset ι) {T1 : ℝ} {c d : ι → ℝ × ℝ → ℝ}
    (hc : ∀ i,PieceSmooth T1 (c i) ∧ PieceSmooth T1 (d i)) {t : ℝ} (ht : t ≠ T1)
    (r : Fin 3 → Option ({i // i ∈ S} × Bool)) (x : ℝ) :
    HasDerivAt (fun t => phiW τ S c d t (r 0) x*phiW τ S c d t (r 1) x*phiW τ S c d t (r 2) x)
      (phiWt τ T1 S c d t (r 0) x*phiW τ S c d t (r 1) x*phiW τ S c d t (r 2) x+
        phiW τ S c d t (r 0) x*phiWt τ T1 S c d t (r 1) x*phiW τ S c d t (r 2) x+
        phiW τ S c d t (r 0) x*phiW τ S c d t (r 1) x*phiWt τ T1 S c d t (r 2) x) t := by
  have h0 := phiW_tderiv τ S hc ht (r 0) x
  have h1 := phiW_tderiv τ S hc ht (r 1) x
  have h2 := phiW_tderiv τ S hc ht (r 2) x
  convert (h0.mul h1).mul h2 using 1
  simp only [Pi.mul_apply]
  ring

end
end SlabHeat3D
