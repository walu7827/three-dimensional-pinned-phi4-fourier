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

section
open FiniteMin ProdBasis FejerHolder
open scoped ComplexConjugate

/-- **The kernels of the correction are bounded**: `|H v|\le\frac{T(G/ν^2)^3}{2ν}|v|` for
`H=\mathrm{HmC}(c_3)`, the off-diagonal part of the cut three-link return (`cut3_dec`). -/
theorem HmC_c3_vec {n M : ℕ} [NeZero M] {ν : ℝ} (p : 0<ν) {g : Fin 3 → Bool → SlabWave → ℂ}
    (hg : ∀ l s k,g l (!s) (-k)=conj (g l s k)) {G : ℝ} (hG : 0 ≤ G) (hgb : ∀ l b k,‖g l b k‖ ≤ G)
    {T : ℝ} (hT : 0 ≤ T) (v : SlabCoord (Site n M) → ℝ) :
    ∑ x,(HmC (n:=n) (M:=M) ν (c3 ν g T) *ᵥ v) x^2 ≤ (T*(G*(1/ν^2))^3/(2*ν))^2*∑ x,v x^2 := by
  have hc : ∀ k s s',c3 (n:=n) (M:=M) ν g T (-k) (!s) (!s')=conj (c3 ν g T k s s') :=
    fun k s s' => wave_flip (cut3_act (n:=n) (M:=M) p hg T) k s s'
  have hcb : ∀ k s s',‖c3 (n:=n) (M:=M) ν g T k s s'‖ ≤ T*(G*(1/ν^2))^3 := by
    intro k s s'
    unfold c3
    rw [norm_mul,norm_mul,Complex.norm_conj]
    have a1 := bare_polar_bound s true
    have a2 := bare_polar_bound s' true
    have a3 := sym3_norm (n:=n) (M:=M) p hG hgb hT k s'
    calc ‖energyPolar s true‖*‖energyPolar s' true‖*‖sym3 ν g T k s'‖ ≤ 1*1*(T*(G*(1/ν^2))^3) :=
          mul_le_mul (mul_le_mul a1 a2 (norm_nonneg _) zero_le_one) a3 (norm_nonneg _) (by norm_num)
      _ = _ := by ring
  have h0 : 0 ≤ T*(G*(1/ν^2))^3/(2*ν) := by positivity
  exact vec_of_legOp (fun Z => HmC_leg_norm hc h0 (fun β => offC_norm p hcb β) 0 Z) v

end

end SlabHeat3D
