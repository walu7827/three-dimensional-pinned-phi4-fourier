import SlabHeat3D.SpecNeumann
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! # M3, Lemma st-spec: the left end equation

Paper (proof of Lemma st-spec, "End equations and counting"). Let `b_c`,
`b_s` be `(D_θy)_{-1}-(D_θy)_0` for the cosine and sine inputs
`cos((i+½)θ)`, `sin((i+½)θ)`. With
`φ=arctan(εb_c/(2sin(θ/2)-εb_s))` and the input `cos((i+½)θ-φ)` one gets
`y_{-1}=y_0`, "since the uncorrected cosine has end difference zero and the
sine `-2sin(θ/2)`".

The solution of `y=u+εD_θy` is written as a linear map of the input
(`Ring.inverse (1-εT)` on the slab, the outer values by the same formula),
which is what makes the end difference linear in the input.
-/

namespace SlabHeat3D
open Finset Matrix

noncomputable section

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedRing
  Matrix.linftyOpNormedSpace

variable {N : ℕ} (θ ε : ℝ) (WL WR : Matrix (Fin N) (Fin N) ℝ)

/-- The slab solution of `y=u+εD_θy`, linear in the input. -/
def slabSolve (u : ℤ → ℝ) : Fin N → ℝ :=
  Ring.inverse (1-ε • duhamelMatrix θ WL WR) *ᵥ slabVec N u

/-- The solution on `-1 ≤ i ≤ N`: outer values by the same formula. -/
def fullSolve (u : ℤ → ℝ) (i : ℤ) : ℝ :=
  u i+ε*∑ j,duhamelRow θ WL WR i j*slabSolve θ ε WL WR u j

/-- `b(u)=(D_θy)_{-1}-(D_θy)_0`. -/
def endB (u : ℤ → ℝ) : ℝ :=
  ∑ j,(duhamelRow θ WL WR (-1) j-duhamelRow θ WL WR 0 j)*slabSolve θ ε WL WR u j

theorem fullSolve_end (u : ℤ → ℝ) :
    fullSolve θ ε WL WR u (-1)-fullSolve θ ε WL WR u 0=(u (-1)-u 0)+ε*endB θ ε WL WR u := by
  unfold fullSolve endB
  simp only [sub_mul,sum_sub_distrib]; ring

theorem slabSolve_lin (a c : ℝ) (u v : ℤ → ℝ) :
    slabSolve θ ε WL WR (fun i => a*u i+c*v i)=a • slabSolve θ ε WL WR u+c • slabSolve θ ε WL WR v := by
  unfold slabSolve
  have : slabVec N (fun i => a*u i+c*v i)=a • slabVec N u+c • slabVec N v := by
    funext j; simp [slabVec]
  rw [this,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul]

theorem endB_lin (a c : ℝ) (u v : ℤ → ℝ) :
    endB θ ε WL WR (fun i => a*u i+c*v i)=a*endB θ ε WL WR u+c*endB θ ε WL WR v := by
  unfold endB
  rw [slabSolve_lin]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,sum_add_distrib,mul_sum]
  congr 1 <;> apply sum_congr rfl <;> intro j _ <;> ring

/-- Under the Neumann smallness the slab part of `fullSolve` is the fixed
point, so `fullSolve` is the sequence of `duhamel_solution`. -/
theorem fullSolve_fixed {s C : ℝ} (hs : 0<s) (hC : 0 ≤ C)
    (hL : ∀ k j,|WL k j| ≤ C*Real.exp (-s*(((k:ℕ)+(j:ℕ) : ℕ):ℝ)))
    (hR : ∀ k j,|WR k j| ≤ C*Real.exp (-s*(((N-1-(k:ℕ))+(N-1-(j:ℕ)) : ℕ):ℝ)))
    (hε : |ε| *duhamelConst s C<1) (u : ℤ → ℝ) :
    slabVec N (fullSolve θ ε WL WR u)=slabSolve θ ε WL WR u ∧
    ∀ i : ℤ,-1 ≤ i → i ≤ N → fullSolve θ ε WL WR u i=u i+ε*duhamel θ N
      (slabInput WL (slabVec N (fullSolve θ ε WL WR u)))
      (slabInput WR (slabVec N (fullSolve θ ε WL WR u))) i := by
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
  have fix : slabSolve θ ε WL WR u=slabVec N u+ε • (T *ᵥ slabSolve θ ε WL WR u) := by
    have h1 : (1-ε • T) *ᵥ slabSolve θ ε WL WR u=slabVec N u := by
      unfold slabSolve
      rw [Matrix.mulVec_mulVec,Ring.mul_inverse_cancel _ unit,Matrix.one_mulVec]
    rw [Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec] at h1
    rw [← h1]; abel
  have sv : slabVec N (fullSolve θ ε WL WR u)=slabSolve θ ε WL WR u := by
    funext j
    have := congrFun fix j
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at this
    rw [this]
    simp only [slabVec,fullSolve,Matrix.mulVec,dotProduct,T,duhamelMatrix]
  refine ⟨sv,fun i _ _ => ?_⟩
  rw [sv,duhamel_eq_row]; rfl

/-- The cosine and sine inputs and the phase-shifted input. -/
def cosInput (θ : ℝ) (i : ℤ) : ℝ := Real.cos ((i+1/2)*θ)
def sinInput (θ : ℝ) (i : ℤ) : ℝ := Real.sin ((i+1/2)*θ)
def phaseInput (θ φ : ℝ) (i : ℤ) : ℝ := Real.cos ((i+1/2)*θ-φ)

theorem phaseInput_eq (θ φ : ℝ) :
    phaseInput θ φ=fun i => Real.cos φ*cosInput θ i+Real.sin φ*sinInput θ i := by
  funext i; simp only [phaseInput,cosInput,sinInput,Real.cos_sub]; ring

theorem cosInput_end (θ : ℝ) : cosInput θ (-1)-cosInput θ 0=0 := by
  simp only [cosInput]; push_cast
  rw [show (-1+1/2:ℝ)*θ=-(θ/2) by ring,show ((0:ℝ)+1/2)*θ=θ/2 by ring,Real.cos_neg,sub_self]

theorem sinInput_end (θ : ℝ) : sinInput θ (-1)-sinInput θ 0=-2*Real.sin (θ/2) := by
  simp only [sinInput]; push_cast
  rw [show (-1+1/2:ℝ)*θ=-(θ/2) by ring,show ((0:ℝ)+1/2)*θ=θ/2 by ring,Real.sin_neg]; ring

/-- The end phase `φ(θ)=arctan(εb_c/(2sin(θ/2)-εb_s))`. -/
def endPhase : ℝ :=
  Real.arctan (ε*endB θ ε WL WR (cosInput θ)/(2*Real.sin (θ/2)-ε*endB θ ε WL WR (sinInput θ)))

/-- **The left end equation.** If the denominator `2sin(θ/2)-εb_s` is
positive, the input `cos((i+½)θ-φ)` with the end phase gives `y_{-1}=y_0`. -/
theorem left_end_equation (hd : 0<2*Real.sin (θ/2)-ε*endB θ ε WL WR (sinInput θ)) :
    fullSolve θ ε WL WR (phaseInput θ (endPhase θ ε WL WR)) (-1)=
      fullSolve θ ε WL WR (phaseInput θ (endPhase θ ε WL WR)) 0 := by
  set φ := endPhase θ ε WL WR
  set bc := endB θ ε WL WR (cosInput θ)
  set bs := endB θ ε WL WR (sinInput θ)
  set d := 2*Real.sin (θ/2)-ε*bs
  have e := fullSolve_end θ ε WL WR (phaseInput θ φ)
  rw [phaseInput_eq,endB_lin] at e
  have u1 : (Real.cos φ*cosInput θ (-1)+Real.sin φ*sinInput θ (-1))-
      (Real.cos φ*cosInput θ 0+Real.sin φ*sinInput θ 0)=Real.sin φ*(-2*Real.sin (θ/2)) := by
    have := cosInput_end θ; have := sinInput_end θ
    linear_combination Real.cos φ*cosInput_end θ+Real.sin φ*sinInput_end θ
  rw [u1] at e
  rw [← phaseInput_eq] at e
  have tanφ : Real.sin φ*d=Real.cos φ*(ε*bc) := by
    have hc : 0<Real.cos φ := Real.cos_arctan_pos _
    have ht : Real.tan φ=ε*bc/d := Real.tan_arctan _
    rw [Real.tan_eq_sin_div_cos,div_eq_div_iff hc.ne' hd.ne'] at ht
    linarith
  have : Real.sin φ*(-2*Real.sin (θ/2))+ε*(Real.cos φ*bc+Real.sin φ*bs)=0 := by
    have : d=2*Real.sin (θ/2)-ε*bs := rfl
    rw [this] at tanφ; linear_combination -tanφ
  linarith

end
end SlabHeat3D
