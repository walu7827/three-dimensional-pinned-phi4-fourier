import SlabHeat3D.M4WeakOne
import SlabHeat3D.M4Descent

/-!
# M4: one degree of le:gr-weak on the slab

growing.tex, proof of le:gr-weak: the single step with the equation
`𝖡_ix_i=-ε𝖱x_{i-2}+F_i`, `‖F_i‖≤E_i(n^{-1}+εd_{i+2}(x))`. Composing
`slab_weak_one` (`F=𝖡a+ε𝖱a_lo`) with `slab_F_bound` gives, for every reading
`D_I` of the coefficient `a` of degree `2(i+1)+2`
(`slab_weak_degree`): `‖D_Ia‖≤h^{-1/2}√C₁‖a‖+√h√C₁·F̄+13K_r‖a‖+ε(2i+2)C_r‖a_lo‖`,
`F̄` the bound of `slab_F_bound` (descent read by the equal-site position
columns of `a_hi`).
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor
open scoped BigOperators Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs
local notation "O" => slotObservable hν zero_le_one hε
local notation "H" => MeasureTheory.Lp ℝ 2 (gibbs n M ν 1 ε)
local notation "PS" => gibbsPolynomialSpace (n:=n) (M:=M) hν zero_le_one hε
local notation "GR" => grV (n:=n) (M:=M) hν zero_le_one hε
local notation "KG" => kgV (n:=n) (M:=M) hν zero_le_one hε

/-- **One degree of le:gr-weak on the slab.** -/
theorem slab_weak_degree {i : ℕ} (sl : Fin 3 → Fin (2*(i+1)+2)) (hsl : Injective sl) (dd : J) {C h : ℝ}
    (hc : 0<C) (hh : 0<h) (decay : ∀ u ∈ Set.Icc (0:ℝ) h,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (p : Fin 3 → Bool) (τ : Fin 3 → I → Option I) (hτ : ∀ k,OptInj (τ k))
    (hn : 0<n) (m : ℕ) (hm : i+3 ≤ m+1) (y : PS (2*(m+1)))
    {r r₂ : ℝ} (hr : 0 ≤ r)
    {O₁ : symmetricTensors J (2*(i+1)+1+1) →ₗ[ℂ] (Phase n M → ℂ)} {E Q}
    (hD : DiagonalGradeEstimate U ν 1 ε r O₁ E Q)
    {O₂ : symmetricTensors J (2*(i+2)+1+1) →ₗ[ℂ] (Phase n M → ℂ)} {E₂ Q₂}
    (hD₂ : DiagonalGradeEstimate U ν 1 ε r₂ O₂ E₂ Q₂)
    (hεN : 6*(ε/ν^4)*(pairs (2*(i+1)+2)).card ≤ 1)
    {alo : SlotArray J (2*i+2)} (hlo : SlotSymmetric alo)
    (elo : (O U alo).val=((GR m ⟨i+1,by omega⟩ y : PS (2*(m+1))) : H))
    {a : SlotArray J (2*(i+1)+2)} (ha : SlotSymmetric a)
    (emid : (O U a).val=((GR m ⟨i+2,by omega⟩ y : PS (2*(m+1))) : H))
    {ahi : SlotArray J (2*(i+2)+2)} (hhi : SlotSymmetric ahi)
    (ehi : (O U ahi).val=((GR m ⟨i+3,by omega⟩ y : PS (2*(m+1))) : H)) :
    ‖readL sl hsl (fun k i => offCol U (p k) (τ k) i) (WithLp.toLp 2 a : Ten J (2*(i+1)+2))‖ ≤
      (Real.sqrt h)⁻¹*Real.sqrt (weakC1 ν ε C h (offPairs sl).card)*‖(WithLp.toLp 2 a : Ten J (2*(i+1)+2))‖+
      Real.sqrt h*Real.sqrt (weakC1 ν ε C h (offPairs sl).card)*
      (2*(Real.sqrt (1+ε*r)*‖((GR m ⟨i+2,by omega⟩ (KG (m+1) y) : PS (2*(m+1))) : H)‖/n+
        ε*((((2*i+3:ℕ):ℝ)+1)*((2*i+3:ℕ)+2)*((2*i+3:ℕ)+3)*
          ‖readL (firstThree (2*i+3)) (firstThree_inj (2*i+3)) (fun _ l => energyPositionRow U⁻¹ l)
            (WithLp.toLp 2 ahi : Ten J (2*i+3+3))‖)+
        ε*(raiseCost ν (2*i+2+1)*Real.sqrt (((2*i+2+4).factorial:ℝ)/(2*i+2+2).factorial)*
          (ε*r₂*‖(WithLp.toLp 2 ahi : Ten J (2*(i+2)+2))‖))+
        ε^2*r*‖(WithLp.toLp 2 a : Ten J (2*(i+1)+2))‖+
        3*ε^2*‖dSum (fun l => energyPositionRow U⁻¹ l)
          (pOp (fun l => energyPositionRow U⁻¹ l) (energyDriftMatrix U)ᵀ (WithLp.toLp 2 a : Ten J (2*(i+1)+2)))‖+
        ε*(ε*r)*‖(WithLp.toLp 2 (slotRaise U⁻¹ alo) : Ten J (2*(i+1)+2))‖+
        3*ε^2*‖dSum (fun l => energyPositionRow U⁻¹ l) (WithLp.toLp 2 (slotRaise U⁻¹ alo) : Ten J (2*(i+1)+2))‖))+
      13*weakKr ν ε C h (offPairs sl).card (pairs (2*(i+1)+2) \ offPairs sl).card*
        ‖(WithLp.toLp 2 a : Ten J (2*(i+1)+2))‖+
      ε*(((2*i+1:ℕ):ℝ)+1)*riseC ν ε C h (pairs (2*(i+1)+2)).card*‖(WithLp.toLp 2 alo : Ten J (2*i+2))‖ := by
  have h1 := slab_weak_one hν hε hs (d:=2*i+1) sl hsl dd hc hh decay p τ hτ hεN (WithLp.toLp 2 a) hlo
  have hF := slab_F_bound hν zero_le_one hε hs hn m hm y hr hD hD₂ hεN hlo elo ha emid hhi ehi
  have e1 : (pairs (2*i+1+3) \ offPairs sl).card=(pairs (2*(i+1)+2) \ offPairs sl).card := rfl
  have e2 : (pairs (2*i+1+3)).card=(pairs (2*(i+1)+2)).card := rfl
  rw [e1,e2] at h1
  have h0 : 0 ≤ Real.sqrt h*Real.sqrt (weakC1 ν ε C h (offPairs sl).card) := by positivity
  exact h1.trans (add_le_add (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hF h0)) le_rfl) le_rfl)

end

end SlabHeat3D
