import Mathlib.Analysis.Calculus.MeanValue

/-! # M3, Proposition pr:gap: periodicity removes the constant gradient

Paper (proof of Proposition pr:gap): "Comparing any other velocity with
two vertices gives `∇f^♯=cV+b`. Periodicity forces `b=0`."

If `∇F=c∇Ω+L` with `L` a constant linear form, and `F`, `Ω` are periodic
under a family of periods on which only `L=0` vanishes, then
`F=cΩ+d`.
-/

namespace SlabHeat3D

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Periodicity forces `b=0`**: `F=cΩ+d`. -/
theorem periodic_gradient {F Ω : E → ℝ} (hF : Differentiable ℝ F) (hΩ : Differentiable ℝ Ω) {c : ℝ}
    {L : E →L[ℝ] ℝ} (hd : ∀ k,fderiv ℝ F k=c • fderiv ℝ Ω k+L) {ι : Type*} (per : ι → E)
    (hFp : ∀ k j,F (k+per j)=F k) (hΩp : ∀ k j,Ω (k+per j)=Ω k)
    (span : ∀ L' : E →L[ℝ] ℝ,(∀ j,L' (per j)=0) → L'=0) :
    L=0 ∧ ∃ d : ℝ,∀ k,F k=c*Ω k+d := by
  set Hf : E → ℝ := fun k => F k-c*Ω k-L k
  have hH : Differentiable ℝ Hf := (hF.sub (hΩ.const_mul c)).sub L.differentiable
  have dH : ∀ k,fderiv ℝ Hf k=0 := by
    intro k
    have e1 : fderiv ℝ Hf k=fderiv ℝ F k-c • fderiv ℝ Ω k-L := by
      have := (((hF k).hasFDerivAt.sub ((hΩ k).hasFDerivAt.const_mul c)).sub L.hasFDerivAt)
      exact this.fderiv
    rw [e1,hd]; abel
  have const (x y : E) : Hf x=Hf y := is_const_of_fderiv_eq_zero hH dH x y
  have L0 : L=0 := by
    refine span L fun j => ?_
    have := const (per j) 0
    simp only [Hf] at this
    have f1 := hFp 0 j; have o1 := hΩp 0 j
    rw [zero_add] at f1 o1
    rw [f1,o1,map_zero] at this
    linarith
  refine ⟨L0,Hf 0,fun k => ?_⟩
  have := const k 0
  simp only [Hf,L0,ContinuousLinearMap.zero_apply,sub_zero] at this ⊢
  linarith

end SlabHeat3D
