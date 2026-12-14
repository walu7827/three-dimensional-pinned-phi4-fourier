import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus

/-! # M3, Lemma st-spec: reduction to a second-order difference equation

Paper (proof of Lemma st-spec, first paragraph). With `H=h(P)+εV` and
`G_x(z)=(h(z)-h(x))/(z-x)`, `h(z)-h(x)=G_x(z)(z-x)`, so
`h(P)-h(x)=G_x(P)(P-x)`, and when `G_x` does not vanish on the spectrum of `P`,
`Hy=h(x)y` is equivalent to `(P-x)y=-εW y` with `W=G_x(P)^{-1}V`.

`h(P)` and `G_x(P)` are the functional calculus of the symmetric matrix `P`.
The paper's bound `G_x=1+O(ε)` gives the non-vanishing; it is a hypothesis
here and is supplied by Lemma st-symbol.
-/

namespace SlabHeat3D
open Matrix

noncomputable section

variable {N : ℕ}

/-- **Reduction of the eigenvalue equation.** -/
theorem functional_reduction (P V : Matrix (Fin N) (Fin N) ℝ) (hP : IsSelfAdjoint P)
    {h G : ℝ → ℝ} (hh : Continuous h) (hG : Continuous G) {x ε : ℝ}
    (hfac : ∀ z,G z*(z-x)=h z-h x) (hne : ∀ z ∈ spectrum ℝ P,G z ≠ 0) (y : Fin N → ℝ) :
    (cfc h P+ε • V) *ᵥ y=h x • y ↔
      (P-x • (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ y=-(ε • ((cfc (fun z => (G z)⁻¹) P*V) *ᵥ y)) := by
  set Q := cfc G P
  set R := cfc (fun z => (G z)⁻¹) P
  have hsub : cfc h P-h x • (1 : Matrix (Fin N) (Fin N) ℝ)=Q*(P-x • 1) := by
    have e1 : cfc (fun z => h z-h x) P=cfc h P-h x • (1 : Matrix (Fin N) (Fin N) ℝ) := by
      rw [cfc_sub (fun z => h z) (fun _ => h x) P hh.continuousOn continuousOn_const,cfc_const (h x) P,
        Algebra.algebraMap_eq_smul_one]
    have e2 : cfc (fun z => z-x) P=P-x • (1 : Matrix (Fin N) (Fin N) ℝ) := by
      rw [cfc_sub (fun z => z) (fun _ => x) P continuousOn_id continuousOn_const,cfc_id' ℝ P,cfc_const x P,
        Algebra.algebraMap_eq_smul_one]
    rw [← e1,← e2,← cfc_mul G (fun z => z-x) P hG.continuousOn (continuousOn_id.sub continuousOn_const)]
    exact cfc_congr fun z _ => (hfac z).symm
  have hRQ : R*Q=1 := by
    rw [← cfc_mul (fun z => (G z)⁻¹) G P ?_ hG.continuousOn]
    · rw [← cfc_one ℝ P]
      exact cfc_congr fun z hz => inv_mul_cancel₀ (hne z hz)
    · exact ContinuousOn.inv₀ hG.continuousOn hne
  have hQR : Q*R=1 := by
    rw [← cfc_mul G (fun z => (G z)⁻¹) P hG.continuousOn ?_]
    · rw [← cfc_one ℝ P]
      exact cfc_congr fun z hz => mul_inv_cancel₀ (hne z hz)
    · exact ContinuousOn.inv₀ hG.continuousOn hne
  have key : (cfc h P+ε • V) *ᵥ y-h x • y=Q *ᵥ ((P-x • (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ y)+ε • (V *ᵥ y) := by
    rw [Matrix.mulVec_mulVec,← hsub,Matrix.add_mulVec,Matrix.sub_mulVec,Matrix.smul_mulVec,
      Matrix.smul_mulVec,Matrix.one_mulVec]
    abel
  constructor
  · intro hy
    have h0 : Q *ᵥ ((P-x • (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ y)=-(ε • (V *ᵥ y)) := by
      rw [hy,sub_self] at key; exact (neg_eq_of_add_eq_zero_left key.symm).symm
    have := congrArg (R *ᵥ ·) h0
    simp only at this
    rw [Matrix.mulVec_mulVec _ R Q,hRQ,Matrix.one_mulVec,Matrix.mulVec_neg,Matrix.mulVec_smul] at this
    rw [this,← Matrix.mulVec_mulVec]
  · intro hy
    rw [hy,Matrix.mulVec_neg,Matrix.mulVec_smul,Matrix.mulVec_mulVec,← mul_assoc,hQR,one_mul,
      neg_add_cancel] at key
    exact sub_eq_zero.mp key

end
end SlabHeat3D
