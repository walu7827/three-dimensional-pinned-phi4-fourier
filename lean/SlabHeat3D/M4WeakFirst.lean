import SlabHeat3D.M4WeakChain

/-!
# M4: the end of the iteration of le:gr-weak (first bound)

growing.tex, proof of le:gr-weak: "The final reading is bounded by the norm
of the last solution, and the product in front of it is at most `n^{-1}`".

* `dRead_le_norm` — every reading has norm at most `P²` times the tensor
  (one Bessel family and two bounded columns, `read3_bessel`);
* `slab_weak_first` — with `e^{5A_0-5A_H}≤n^{-1}`:
  `d_{i_0}≤n^{-1/2}(15e^{2A_0}+P²X_{i_0+H+1})`.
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

/-- **A reading is bounded by the tensor**: `d_j(K)≤P²‖K‖`. -/
theorem dRead_le_norm {j : ℕ} (K : Ten J j) : dRead U K ≤ physRowConst ν^2*‖K‖ := by
  have hP := one_le_physRowConst ν
  have hP0 : 0 ≤ physRowConst ν := by linarith
  refine dRead_le U K (by positivity) fun sl hsl p τ hτ => ?_
  have h2 : ‖readL sl hsl (fun k i => offCol U (p k) (τ k) i) K‖^2 ≤ (physRowConst ν^2*‖K‖)^2 := by
    rw [norm_readL_sq]
    refine (read3_bessel sl hsl (fun k i => offCol U (p k) (τ k) i) 0 hP0
      (fun v => offCol_bessel hν hε hs (p 0) (τ 0) (hτ 0) v)
      (fun k _ i => offCol_length hν hε hs (p k) (τ k) i) K).trans ?_
    have : physRowConst ν*physRowConst ν^2 ≤ (physRowConst ν^2)^2 := by
      have : physRowConst ν ≤ physRowConst ν^2 := by nlinarith
      calc physRowConst ν*physRowConst ν^2 ≤ physRowConst ν^2*physRowConst ν^2 :=
            mul_le_mul_of_nonneg_right this (by positivity)
        _ = _ := by ring
    calc physRowConst ν*physRowConst ν^2*‖K‖^2 ≤ (physRowConst ν^2)^2*‖K‖^2 :=
          mul_le_mul_of_nonneg_right this (sq_nonneg _)
      _ = _ := by ring
  exact abs_le_of_sq_le_sq' h2 (by positivity) |>.2

/-- **The first bound of le:gr-weak on the slab**, before choosing `A_0`:
if the product in front of the last reading is at most `n^{-1}`, then
`d_{i_0}≤n^{-1/2}(15e^{2A_0}+P²X_{i_0+H+1})`. -/
theorem slab_weak_first {i0 HH m : ℕ} (hm : i0+HH+2 ≤ m+1) (y : PS (2*(m+1)))
    (x : (k : ℕ) → SlotArray J (2*k+2)) (hx : ∀ k,SlotSymmetric (x k))
    (ex : ∀ k (hk : k ≤ m),(O U (x k)).val=((GR m ⟨k+1,by omega⟩ y : PS (2*(m+1))) : H))
    {rb : ℕ → ℝ} (hrbm : Monotone rb) (hDg : ∀ i : ℕ,i ≤ i0+HH → ∃ (r : ℝ)
      (O₁ : symmetricTensors J (2*(i+1)+1+1) →ₗ[ℂ] (Phase n M → ℂ)) (E : _)
      (Q : _),DiagonalGradeEstimate U ν 1 ε r O₁ E Q ∧ 0 ≤ r ∧ r ≤ rb i)
    (hεN : ∀ i,i ≤ i0+HH → 6*(ε/ν^4)*(pairs (2*(i+1)+2)).card ≤ 1)
    {C : ℝ} (hc : 0<C) (decay : ∀ u ∈ Set.Icc (0:ℝ) n,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    (hn : 0<n) {X : ℕ → ℝ} (hXm : Monotone X) (hX : ∀ k,0 ≤ X k) {L A0 : ℝ} (hL : 0 ≤ L)
    (hε' : ε ≤ L/Real.sqrt n) (hA0 : 1 ≤ 4*A0)
    (hEA : ∀ h' < HH,weakE ν C L (rb (i0+h'+1)) (X (i0+h'+2)) (i0+h')*(2+L) ≤ Real.exp (A0*(11/10)^h'/2))
    (hnorm : ∀ k ≤ m,‖(WithLp.toLp 2 (x k) : Ten J (2*k+2))‖ ≤ X k)
    (hK : ∀ k (hk : k+1 ≤ m),1 ≤ k → ‖((GR m ⟨k+1,by omega⟩ (KG (m+1) y) : PS (2*(m+1))) : H)‖ ≤ X k)
    (hfin : Real.exp (5*A0-5*(A0*(11/10)^HH)) ≤ (n:ℝ)⁻¹) :
    dRead U (WithLp.toLp 2 (x (i0+1)) : Ten J (2*(i0+1)+2)) ≤
      (Real.sqrt n)⁻¹*(15*Real.exp (2*A0)+physRowConst ν^2*X (i0+HH+1)) := by
  have h := slab_weak_chain hν hε hs hm y x hx ex hrbm hDg hεN hc decay hn hXm hX hL hε' hA0 hEA hnorm hK
  have hnr : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hP0 : 0 ≤ physRowConst ν := physRowConst_nonneg ν
  have hlast : dRead U (WithLp.toLp 2 (x (i0+HH+1)) : Ten J (2*(i0+HH+1)+2)) ≤ physRowConst ν^2*X (i0+HH+1) :=
    (dRead_le_norm hν hε hs _).trans (mul_le_mul_of_nonneg_left (hnorm _ (by omega)) (by positivity))
  have hPX : 0 ≤ physRowConst ν^2*X (i0+HH+1) := mul_nonneg (by positivity) (hX _)
  have sn : 0<Real.sqrt n := Real.sqrt_pos.mpr (by linarith)
  have hinv : (n:ℝ)⁻¹ ≤ (Real.sqrt n)⁻¹ := by
    rw [inv_le_inv₀ (by linarith) sn]
    calc Real.sqrt n ≤ Real.sqrt n*Real.sqrt n := le_mul_of_one_le_left sn.le (by
          rw [Real.one_le_sqrt]; exact hnr)
      _ = n := Real.mul_self_sqrt (by linarith)
  have hd0 := dRead_nonneg U (WithLp.toLp 2 (x (i0+HH+1)) : Ten J (2*(i0+HH+1)+2))
  have e1 : Real.exp (5*A0-5*(A0*(11/10)^HH))*dRead U (WithLp.toLp 2 (x (i0+HH+1)) : Ten J (2*(i0+HH+1)+2)) ≤
      (Real.sqrt n)⁻¹*(physRowConst ν^2*X (i0+HH+1)) :=
    mul_le_mul (hfin.trans hinv) hlast hd0 (inv_nonneg.mpr sn.le)
  calc _ ≤ _ := h
    _ ≤ 15*((Real.sqrt n)⁻¹*Real.exp (2*A0))+(Real.sqrt n)⁻¹*(physRowConst ν^2*X (i0+HH+1)) := by linarith
    _ = _ := by ring

end

end SlabHeat3D
