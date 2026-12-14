import SlabHeat3D.SpecEnds

/-! # M3, Lemma st-spec: the right end by mirror parity

Paper: "If `Nθ-2φ(θ)=jπ`, the input has mirror parity `(-1)^j`, which `D_θ`
preserves, so the right end condition also holds." The mirror is
`i ↦ N-1-i` (it exchanges `-1` and `N`, `0` and `N-1`); `W^R` is the mirror
image of `W^L`.
-/

namespace SlabHeat3D
open Finset Matrix

noncomputable section

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedRing
  Matrix.linftyOpNormedSpace

variable {N : ℕ} (θ ε : ℝ) (WL WR : Matrix (Fin N) (Fin N) ℝ)

theorem rightKernel_mirror (k : Fin N) (i : ℤ) :
    rightKernel θ (Fin.rev k:ℕ) ((N:ℤ)-1-i)=leftKernel θ (k:ℕ) i := by
  have hk := k.isLt
  have e : ((Fin.rev k:ℕ):ℤ)=(N:ℤ)-1-(k:ℕ) := by rw [Fin.val_rev]; omega
  unfold rightKernel leftKernel
  rw [e]
  by_cases c : i<(k:ℕ)
  · rw [if_pos (by omega),if_pos c]; congr 1; ring
  · rw [if_neg (by omega),if_neg c]

theorem leftKernel_mirror (k : Fin N) (i : ℤ) :
    leftKernel θ (Fin.rev k:ℕ) ((N:ℤ)-1-i)=rightKernel θ (k:ℕ) i := by
  have hk := k.isLt
  have e : ((Fin.rev k:ℕ):ℤ)=(N:ℤ)-1-(k:ℕ) := by rw [Fin.val_rev]; omega
  unfold rightKernel leftKernel
  rw [e]
  by_cases c : ((k:ℕ):ℤ) < i
  · rw [if_pos (by omega),if_pos c]; congr 1; ring
  · rw [if_neg (by omega),if_neg c]

variable {WL WR}

theorem duhamelRow_mirror (hmir : ∀ k j,WR k j=WL (Fin.rev k) (Fin.rev j)) (i : ℤ) (j : Fin N) :
    duhamelRow θ WL WR ((N:ℤ)-1-i) (Fin.rev j)=duhamelRow θ WL WR i j := by
  have hmir' (k j : Fin N) : WL k j=WR (Fin.rev k) (Fin.rev j) := by rw [hmir]; simp
  unfold duhamelRow
  rw [← Equiv.sum_comp Fin.revPerm]
  apply sum_congr rfl; intro k _
  simp only [Fin.revPerm_apply]
  rw [leftKernel_mirror,rightKernel_mirror,← hmir',hmir]
  ring

/-- The input with mirror parity `σ` gives a solution with mirror parity `σ`. -/
theorem fullSolve_mirror {s C : ℝ} (hs : 0<s) (hC : 0 ≤ C)
    (hL : ∀ k j,|WL k j| ≤ C*Real.exp (-s*(((k:ℕ)+(j:ℕ) : ℕ):ℝ)))
    (hR : ∀ k j,|WR k j| ≤ C*Real.exp (-s*(((N-1-(k:ℕ))+(N-1-(j:ℕ)) : ℕ):ℝ)))
    (hε : |ε| *duhamelConst s C<1)
    (hmir : ∀ k j,WR k j=WL (Fin.rev k) (Fin.rev j)) {σ : ℝ} (u : ℤ → ℝ)
    (hu : ∀ i,u ((N:ℤ)-1-i)=σ*u i) (i : ℤ) :
    fullSolve θ ε WL WR u ((N:ℤ)-1-i)=σ*fullSolve θ ε WL WR u i := by
  set T := duhamelMatrix θ WL WR
  have K0 : 0 ≤ duhamelConst s C := by
    unfold duhamelConst
    have : 0 ≤ ∑' k : ℕ,((k:ℝ)+1)*Real.exp (-s)^k := tsum_nonneg fun k => by positivity
    have : 0 ≤ ∑' k : ℕ,Real.exp (-s)^k := tsum_nonneg fun k => by positivity
    positivity
  have hT : ‖T‖ ≤ duhamelConst s C := linfty_norm_le K0 fun i =>
    duhamelRow_sum_le hs hC θ hL hR (by omega) (by have := i.isLt; omega)
  have hq : ‖ε • T‖<1 := by
    calc ‖ε • T‖ ≤ ‖ε‖*‖T‖ := norm_smul_le _ _
      _ ≤ |ε| *duhamelConst s C := by rw [Real.norm_eq_abs]; gcongr
      _ < 1 := hε
  have unit : IsUnit (1-ε • T) := (Units.oneSub (ε • T) hq).isUnit
  set y := slabSolve θ ε WL WR u
  have hy : (1-ε • T) *ᵥ y=slabVec N u := by
    simp only [y,slabSolve]
    rw [Matrix.mulVec_mulVec,Ring.mul_inverse_cancel _ unit,Matrix.one_mulVec]
  have Trev (a b : Fin N) : T (Fin.rev a) (Fin.rev b)=T a b := by
    simp only [T,duhamelMatrix]
    have := duhamelRow_mirror θ hmir ((a:ℕ):ℤ) b
    rw [← this]; congr 1
    rw [Fin.val_rev]; have := a.isLt; omega
  -- `z_j=σ y_{rev j}` solves the same equation, hence equals `y`
  let z : Fin N → ℝ := fun j => σ*y (Fin.rev j)
  have hz : (1-ε • T) *ᵥ z=slabVec N u := by
    funext a
    have := congrFun hy (Fin.rev a)
    simp only [Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec,Pi.sub_apply,Pi.smul_apply,
      smul_eq_mul] at this ⊢
    simp only [Matrix.mulVec,dotProduct,slabVec] at this ⊢
    have hua := hu ((Fin.rev a:ℕ):ℤ)
    rw [show (N:ℤ)-1-((Fin.rev a:ℕ):ℤ)=((a:ℕ):ℤ) by rw [Fin.val_rev]; have := a.isLt; omega] at hua
    rw [hua,← this]
    have rs : (∑ x,T a x*(σ*y (Fin.rev x)))=σ*∑ x,T (Fin.rev a) x*y x := by
      rw [mul_sum,← Equiv.sum_comp Fin.revPerm]
      apply sum_congr rfl; intro x _
      simp only [Fin.revPerm_apply,Fin.rev_rev]
      rw [← Trev a (Fin.rev x),Fin.rev_rev]; ring
    simp only [z]; rw [rs]; ring
  have zy : z=y := by
    have e1 : Ring.inverse (1-ε • T) *ᵥ ((1-ε • T) *ᵥ z)=z := by
      rw [Matrix.mulVec_mulVec,Ring.inverse_mul_cancel _ unit,Matrix.one_mulVec]
    rw [hz] at e1
    exact e1.symm
  -- the full solution
  unfold fullSolve
  rw [hu]
  have rs : (∑ j,duhamelRow θ WL WR ((N:ℤ)-1-i) j*y j)=σ*∑ j,duhamelRow θ WL WR i j*y j := by
    rw [mul_sum,← Equiv.sum_comp Fin.revPerm]
    apply sum_congr rfl; intro j _
    simp only [Fin.revPerm_apply]
    rw [duhamelRow_mirror θ hmir]
    have := congrFun zy (Fin.rev j)
    simp only [z,Fin.rev_rev] at this
    rw [← this]; ring
  rw [rs]; ring

theorem cos_nat_pi_sub (j : ℕ) (x : ℝ) : Real.cos (j*Real.pi-x)=(-1)^j*Real.cos x := by
  rw [Real.cos_sub,Real.cos_nat_mul_pi,Real.sin_nat_mul_pi]; ring

/-- If `Nθ-2φ=jπ`, the input `cos((i+½)θ-φ)` has mirror parity `(-1)^j`. -/
theorem phaseInput_mirror {θ φ : ℝ} {j : ℕ} (hj : N*θ-2*φ=j*Real.pi) (i : ℤ) :
    phaseInput θ φ ((N:ℤ)-1-i)=(-1)^j*phaseInput θ φ i := by
  unfold phaseInput
  rw [← cos_nat_pi_sub]
  congr 1; push_cast
  have : (N:ℝ)*θ=j*Real.pi+2*φ := by linarith
  linear_combination this

/-- **Both end conditions.** If the left end equation holds and
`Nθ-2φ=jπ`, then `y_N=y_{N-1}` as well. -/
theorem right_end_equation {s C : ℝ} (hs : 0<s) (hC : 0 ≤ C)
    (hL : ∀ k j,|WL k j| ≤ C*Real.exp (-s*(((k:ℕ)+(j:ℕ) : ℕ):ℝ)))
    (hR : ∀ k j,|WR k j| ≤ C*Real.exp (-s*(((N-1-(k:ℕ))+(N-1-(j:ℕ)) : ℕ):ℝ)))
    (hε : |ε| *duhamelConst s C<1)
    (hmir : ∀ k j,WR k j=WL (Fin.rev k) (Fin.rev j)) {φ : ℝ} {j : ℕ} (hj : N*θ-2*φ=j*Real.pi)
    (hleft : fullSolve θ ε WL WR (phaseInput θ φ) (-1)=fullSolve θ ε WL WR (phaseInput θ φ) 0) :
    fullSolve θ ε WL WR (phaseInput θ φ) N=fullSolve θ ε WL WR (phaseInput θ φ) ((N:ℤ)-1) := by
  have m := fullSolve_mirror θ ε hs hC hL hR hε hmir (phaseInput θ φ) (phaseInput_mirror hj)
  have a := m (-1)
  have b := m 0
  rw [show (N:ℤ)-1-(-1)=N by ring] at a
  rw [show (N:ℤ)-1-0=(N:ℤ)-1 by ring] at b
  rw [a,b,hleft]

/-- **Eigenvectors from the quantization condition.** If
`2sin(θ/2)-εb_s>0`, `sin θ ≠ 0` and `Nθ-2φ(θ)=jπ` for the end phase `φ`,
then the solution with input `cos((i+½)θ-φ)` solves `(P-x)y=-εWy`,
`x=-2cos θ`, `W=W^L+W^R`. -/
theorem quantized_eigenvector {s C : ℝ} (hs : 0<s) (hC : 0 ≤ C) (hθ : Real.sin θ ≠ 0)
    (hL : ∀ k j,|WL k j| ≤ C*Real.exp (-s*(((k:ℕ)+(j:ℕ) : ℕ):ℝ)))
    (hR : ∀ k j,|WR k j| ≤ C*Real.exp (-s*(((N-1-(k:ℕ))+(N-1-(j:ℕ)) : ℕ):ℝ)))
    (hε : |ε| *duhamelConst s C<1)
    (hmir : ∀ k j,WR k j=WL (Fin.rev k) (Fin.rev j))
    (hd : 0<2*Real.sin (θ/2)-ε*endB θ ε WL WR (sinInput θ))
    {j : ℕ} (hj : N*θ-2*endPhase θ ε WL WR=j*Real.pi) :
    let y := fullSolve θ ε WL WR (phaseInput θ (endPhase θ ε WL WR))
    (pathMatrix N-(-2*Real.cos θ) • (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ slabVec N y=
      -(ε • ((WL+WR) *ᵥ slabVec N y)) := by
  intro y
  have hl := left_end_equation θ ε WL WR hd
  have hr := right_end_equation θ ε hs hC hL hR hε hmir hj hl
  obtain ⟨_,hfix⟩ := fullSolve_fixed θ ε WL WR hs hC hL hR hε (phaseInput θ (endPhase θ ε WL WR))
  have hu (i : ℤ) : phaseInput θ (endPhase θ ε WL WR) (i+1)-2*Real.cos θ*phaseInput θ (endPhase θ ε WL WR) i+
      phaseInput θ (endPhase θ ε WL WR) (i-1)=0 := by
    set φ := endPhase θ ε WL WR
    have key (a : ℝ) : Real.cos (a+θ)-2*Real.cos θ*Real.cos a+Real.cos (a-θ)=0 := by
      rw [Real.cos_add,Real.cos_sub]; ring
    have e1 : (((i+1:ℤ):ℝ)+1/2)*θ-φ=(((i:ℝ)+1/2)*θ-φ)+θ := by push_cast; ring
    have e2 : (((i-1:ℤ):ℝ)+1/2)*θ-φ=(((i:ℝ)+1/2)*θ-φ)-θ := by push_cast; ring
    simp only [phaseInput]; rw [e1,e2]; exact key _
  exact (sine_reduction hθ WL WR _ y hu hfix).2 hl hr

end
end SlabHeat3D
