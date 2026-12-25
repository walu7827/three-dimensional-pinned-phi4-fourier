import SlabHeat3D.M4QDiag

/-!
# M4: the second-order diagonal estimate as `ε²` times a bound

Every term of the bound of `diag_q` carries `ε²`. `diag_qB` writes it as `ε²·diagQ`, so that
the error of growing.tex le:gr-identities line 4 after the multiplication by `n` is
`(nε²)·diagQ` with `nε²→ℓ`: only `diagQ→0` remains (`T` small by the readings, `e^{-rate·r_b}`
by the choice of `r_b`, `ε` and `ερ` by `ε→0`).
-/

namespace SlabHeat3D.EulerSum
open Finset Matrix MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I
variable {ν ε : ℝ} (p : 0<ν) (a : 0≤ε) (s : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M p zero_le_one a s
local notation "F" => driftCost ν 1

/-- **The bound of `diag_q` divided by `ε²`.** `T` is the reading size, `X` the layer size. -/
def diagQ (ν ε ρ : ℝ) (k rb : ℕ) (T X CL : ℝ) : ℝ :=
  2*((crossCost194 ν (k+1)*((∑ j : Fin (k+3),mB ν 1 j (k+2) rb T X)+
            ∑ j : Fin (k+2),sB' ν 1 j (k+2) rb T X)+
          ((k+3:ℕ):ℝ)^2*driftCost ν 1*(cost194 ν (k+2) (k+2)*(Real.sqrt (count194 rb)*(forwardCost ν 1^(k+2-2)*T)+
            Real.exp (-rate194 ν (k+2+(k+2))*rb)*(forwardCost ν 1^(k+2)*X))))+
        (((k+3:ℕ):ℝ)*(3^(k+2)*(forceGapCost ν^2*ε^2)*(driftCost ν 1*X))+
          ((k+3:ℕ):ℝ)*(cost194 ν (k+3) (k+2+1)*(Real.sqrt (count194 rb)*(forwardCost ν 1^(k+2+1-2)*(CL*T))+
            Real.exp (-rate194 ν (k+3+(k+2+1))*rb)*(forwardCost ν 1^(k+2+1)*(CL*X))))+
          (2*Real.exp (chartExponent ν 1 (variationExponent ν 1)*(((k+2+1:ℕ):ℝ)+1)^2)*
            ∑ j : Fin (k+3),((k+2:ℕ)+1)*(CL*mB ν 1 j (k+2) rb T X))+
          3*(ρ*((k+3:ℕ)^2*((1+1/ν)^2*(2*(CL*T)))))+
          ε*ρ*(((k+2+1:ℕ):ℝ)*forceGapCost ν*driftCost ν 1*X)))

include p a s in
/-- **`diag_q` as `ε²·diagQ`.** -/
theorem diag_qB {k : ℕ} {ρ : ℝ} {o : symmetricTensors J (k+3) →ₗ[ℂ] (Phase n M → ℂ)}
    {E : symmetricTensors J (k+3) ≃ₗ[ℂ] symmetricTensors J (k+3)}
    {q : symmetricTensors J (k+3) →ₗ[ℂ] symmetricTensors J (k+3)}
    (diag : DiagonalGradeEstimate (k:=k+2) U ν 1 ε ρ o E q) (ρp : 0 ≤ ρ)
    (sm : ε*Real.exp (2*gradeExponent ν 1*((((k+1+1+1):ℕ):ℝ)+1)^4) ≤ 1/10)
    (sm2 : forceGapCost ν*ε^2 ≤ 1)
    (sm3 : ε*Real.exp (max 0 (degreeExponent ν 1)*(((k+2:ℕ):ℝ)+1)^4) ≤ 1/10)
    (sm4 : ε*Real.exp (max 0 (degreeExponent ν 1)*(((k+1:ℕ):ℝ)+1)^4) ≤ 1/10)
    (x : symmetricTensors J (k+3)) (rb : ℕ) {r : ℕ} {c δ β CL : ℝ}
    (ha : RowQ U (shortChart U) r c δ) (hal : RowQ U (shortChart U*(energyDriftMatrix U)ᵀ) r c δ)
    (hi : RowQ U (shortChart U⁻¹) r c δ) (hil : RowQ U (shortChart U⁻¹*(energyDriftMatrix U)ᵀ) r c δ)
    (hL : ‖(energyDriftMatrix U)ᵀ‖ ≤ CL) (h1 : 1 ≤ CL) (βp : 0 ≤ β) (hc : 0 ≤ c) (hδ : 0 ≤ δ)
    (read : ∀ {d : ℕ} (e : MarkLayout (k+3) d) (u v : Equiv.Perm I) (i c : Bool),
      cLength (read193 ![u,v] U 0 e ![i,c] x.val) ≤ β) :

    layerSize ((q x).val-harmonicAction U x.val-(3*(ε:ℂ)) • selectedDrift U U⁻¹ x.val-
        (ε:ℂ)^2 • massShift194 (star194 U ν ε) U x.val) ≤
      ε^2*diagQ ν ε ρ k rb (tq r c δ β (cLength x.val)/Real.sqrt (slabVolume n M)) (layerSize x.val) CL := by
  have h := diag_q p a s diag ρp sm sm2 sm3 sm4 x rb ha hal hi hil hL h1 βp hc hδ read
  dsimp only at h
  refine h.trans (le_of_eq ?_)
  unfold diagQ
  rw [mul_div_assoc]
  ring

end
end SlabHeat3D.EulerSum
