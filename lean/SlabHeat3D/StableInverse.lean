import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecificLimits.Basic

/-! # M3: the finite-dimensional end of the proof of (stable)

The proof of (stable) in the paper's appendix "The quadratic matrix" argues
by contradiction: along a subsequence there are unit vectors `u` with
`K_e^* u = o(1)`, and the lemmas of the stability appendix show that all
their mass vanishes. "Finite dimensionality gives the inverse bound."

This file proves that last sentence for an arbitrary sequence of
operators on finite-dimensional real inner product spaces: if no
subsequence carries unit approximate null vectors, then eventually the
operators are invertible with a uniform bound on the inverse, and the
same bound holds for the adjoint (`‖(T^*)⁻¹‖=‖T⁻¹‖`).
-/

open Filter Topology

namespace SlabHeat3D
noncomputable section

variable {V : ℕ → Type*} [∀ n, NormedAddCommGroup (V n)] [∀ n, InnerProductSpace ℝ (V n)]
  [∀ n, FiniteDimensional ℝ (V n)]

/-- No subsequence of unit vectors is asymptotically annihilated. -/
def NoApproximateNull (T : ∀ n, V n →L[ℝ] V n) : Prop :=
  ∀ φ : ℕ → ℕ, StrictMono φ → ∀ u : ∀ k, V (φ k), (∀ k, ‖u k‖=1) →
    ¬ Tendsto (fun k => ‖T (φ k) (u k)‖) atTop (𝓝 0)

omit [∀ n, FiniteDimensional ℝ (V n)] in
/-- Contradiction form ⇒ a uniform lower bound for large indices. -/
theorem uniform_lower_of_noApproximateNull {T : ∀ n, V n →L[ℝ] V n} (h : NoApproximateNull T) :
    ∃ c>0, ∃ N, ∀ n ≥ N, ∀ u : V n, c*‖u‖ ≤ ‖T n u‖ := by
  by_contra hc
  push Not at hc
  -- for every k and every N there is n ≥ N and a unit u with ‖T u‖ < 1/(k+1)
  have pick (k N : ℕ) : ∃ n ≥ N, ∃ u : V n, ‖u‖=1 ∧ ‖T n u‖ < 1/((k:ℝ)+1) := by
    obtain ⟨n,hn,u,hu⟩ := hc (1/((k:ℝ)+1)) (by positivity) N
    have u0 : u ≠ 0 := by
      intro e; subst e; simp at hu
    refine ⟨n,hn,‖u‖⁻¹ • u,?_,?_⟩
    · rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr u0)]
    · rw [map_smul,norm_smul,norm_inv,norm_norm]
      have hp : 0<‖u‖ := norm_pos_iff.mpr u0
      rw [inv_mul_lt_iff₀ hp]; linarith
  choose nOf hnOf uOf huOf hTOf using pick
  -- strictly increasing indices
  let φ : ℕ → ℕ := fun k => Nat.rec (nOf 0 0) (fun k m => nOf (k+1) (m+1)) k
  have φs : StrictMono φ := by
    apply strictMono_nat_of_lt_succ; intro k
    show φ k < nOf (k+1) (φ k+1)
    exact Nat.lt_of_succ_le (hnOf _ _)
  have φe (k : ℕ) : ∃ N, φ k = nOf k N := by
    cases k with
    | zero => exact ⟨0,rfl⟩
    | succ k => exact ⟨φ k+1,rfl⟩
  choose Nk hNk using φe
  let u : ∀ k, V (φ k) := fun k => (hNk k) ▸ uOf k (Nk k)
  have hu (k : ℕ) : ‖u k‖=1 := by
    simp only [u]; generalize hNk k = e; revert e
    generalize φ k = m; intro e; subst e; exact huOf _ _
  have hT (k : ℕ) : ‖T (φ k) (u k)‖ < 1/((k:ℝ)+1) := by
    simp only [u]; generalize hNk k = e; revert e
    generalize φ k = m; intro e; subst e; exact hTOf _ _
  apply h φ φs u hu
  apply squeeze_zero (fun k => norm_nonneg _) (fun k => (hT k).le)
  exact tendsto_one_div_add_atTop_nhds_zero_nat

/-- A lower bound `c‖u‖ ≤ ‖Tu‖` on a finite-dimensional space gives an
inverse of norm at most `1/c`. -/
theorem inverse_bound_of_lower {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {T : W →L[ℝ] W} {c : ℝ} (hc : 0<c) (h : ∀ u, c*‖u‖ ≤ ‖T u‖) :
    ∃ S : W →L[ℝ] W, T.comp S=ContinuousLinearMap.id ℝ W ∧ S.comp T=ContinuousLinearMap.id ℝ W ∧
      ‖S‖ ≤ 1/c := by
  have inj : Function.Injective T := by
    intro a b e
    have := h (a-b)
    rw [map_sub,e,sub_self,norm_zero] at this
    have : ‖a-b‖ ≤ 0 := by nlinarith [norm_nonneg (a-b)]
    exact sub_eq_zero.mp (norm_le_zero_iff.mp this)
  have bij : Function.Bijective T :=
    ⟨inj,(LinearMap.injective_iff_surjective (f:=(T : W →ₗ[ℝ] W))).mp inj⟩
  let e := LinearEquiv.ofBijective (T : W →ₗ[ℝ] W) bij
  let S : W →L[ℝ] W := LinearMap.toContinuousLinearMap (e.symm : W →ₗ[ℝ] W)
  have TS (w : W) : T (S w)=w := e.apply_symm_apply w
  have ST (w : W) : S (T w)=w := e.symm_apply_apply w
  refine ⟨S,?_,?_,?_⟩
  · ext w; exact TS w
  · ext w; exact ST w
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro w
    have := h (S w)
    rw [TS] at this
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ hc]; linarith

/-- The inverse bound passes to the adjoint with the same constant:
`‖T^* u‖ ≥ c‖u‖` follows from `‖T u‖ ≥ c‖u‖` in finite dimension. -/
theorem adjoint_lower_of_lower {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {T : W →L[ℝ] W} {c : ℝ} (hc : 0<c) (h : ∀ u, c*‖u‖ ≤ ‖T u‖) (u : W) :
    c*‖u‖ ≤ ‖(ContinuousLinearMap.adjoint T) u‖ := by
  obtain ⟨S,TS,ST,hS⟩ := inverse_bound_of_lower hc h
  -- u = S^* T^* u
  have e : u=(ContinuousLinearMap.adjoint S) ((ContinuousLinearMap.adjoint T) u) := by
    rw [← ContinuousLinearMap.comp_apply,← ContinuousLinearMap.adjoint_comp,TS]
    simp
  have hb : ‖u‖ ≤ (1/c)*‖(ContinuousLinearMap.adjoint T) u‖ := by
    calc ‖u‖ = ‖(ContinuousLinearMap.adjoint S) ((ContinuousLinearMap.adjoint T) u)‖ := by rw [← e]
      _ ≤ ‖ContinuousLinearMap.adjoint S‖*‖(ContinuousLinearMap.adjoint T) u‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (1/c)*‖(ContinuousLinearMap.adjoint T) u‖ := by
        rw [LinearIsometryEquiv.norm_map]
        exact mul_le_mul_of_nonneg_right hS (norm_nonneg _)
  rw [one_div,inv_mul_eq_div,le_div_iff₀ hc] at hb; linarith

/-- **End of the proof of (stable).** If the adjoints `T n^*` carry no
subsequence of unit approximate null vectors, then for large `n` each
`T n` is invertible and `‖(T n)⁻¹‖ ≤ C` uniformly. -/
theorem stable_inverse_of_noApproximateNull {T : ∀ n, V n →L[ℝ] V n}
    (h : NoApproximateNull (fun n => ContinuousLinearMap.adjoint (T n))) :
    ∃ C>0, ∃ N, ∀ n ≥ N, ∃ S : V n →L[ℝ] V n,
      (T n).comp S=ContinuousLinearMap.id ℝ (V n) ∧ S.comp (T n)=ContinuousLinearMap.id ℝ (V n) ∧
        ‖S‖ ≤ C := by
  obtain ⟨c,hc,N,hN⟩ := uniform_lower_of_noApproximateNull h
  refine ⟨1/c,by positivity,N,fun n hn => ?_⟩
  have low : ∀ u, c*‖u‖ ≤ ‖T n u‖ := by
    intro u
    have := adjoint_lower_of_lower hc (hN n hn) u
    simpa using this
  exact inverse_bound_of_lower hc low

end
end SlabHeat3D
