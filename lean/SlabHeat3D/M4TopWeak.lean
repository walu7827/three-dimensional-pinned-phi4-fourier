import SlabHeat3D.M4GrWeak

/-!
# M4: le:gr-weak for an arbitrary test

growing.tex, le:gr-weak, is stated for `‖x‖+‖Π_W𝒦^*x‖\le1`; the read-back of the last rise
(technical.tex, "the last uncancelled rise costs `Ck\exp(C(k+1)^5-k^8/2)`") uses it by
homogeneity. `dRead_smul_le`: `d(cK)\le|c|d(K)`. `dRead_test_le`: for every test `x`,
`d(x_{i+1})\le(‖x‖+‖Π_W𝒦^*x‖)\,n^{-1/2}e^{C(k+1)^5}`.
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor
open scoped BigOperators Matrix InnerProductSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n M : ℕ} [NeZero M]
local notation "I" => Site n M
local notation "J" => SlabCoord I

theorem dRead_smul_le (B : Matrix I I ℝ) {j : ℕ} (c : ℝ) (K : Ten J j) : dRead B (c • K) ≤ |c| * dRead B K := by
  refine dRead_le B _ (mul_nonneg (abs_nonneg _) (dRead_nonneg B K)) fun sl hsl p τ hτ => ?_
  rw [map_smul,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (read_le_dRead B sl hsl p τ hτ K) (abs_nonneg _)

variable {ν ε : ℝ} (hν : 0<ν) (hε : 0≤ε) (hs : 3*ε<ν^4)
local notation "U" => hartreeEnergyRoot n M hν zero_le_one hε hs
local notation "O" => slotObservable hν zero_le_one hε
local notation "H" => MeasureTheory.Lp ℝ 2 (gibbs n M ν 1 ε)
local notation "PS" => gibbsPolynomialSpace (n:=n) (M:=M) hν zero_le_one hε
local notation "GR" => grV (n:=n) (M:=M) hν zero_le_one hε
local notation "KG" => kgV (n:=n) (M:=M) hν zero_le_one hε
local notation "PW" => projW (n:=n) (M:=M) hν zero_le_one hε

set_option maxHeartbeats 4000000 in
/-- **le:gr-weak for an arbitrary test**, by homogeneity. -/
theorem dRead_test_le {C L Cg C1 C2 : ℝ} (hc : 0<C) (hL : 0 ≤ L)
    (hCg : diagonalExponent ν 1 ≤ Cg) (hCg0 : 0 ≤ Cg) (hC1 : 1 ≤ C1)
    (hEA : ∀ k i0 h : ℕ,i0 ≤ 2*k+6 →
      weakE ν C L (gibbsRb Cg (i0+h+1)) (Real.sqrt 2) (i0+h)*(2+L) ≤
        Real.exp (C1*((k:ℝ)+1)^5*(11/10:ℝ)^h/2))
    (hC2 : ∀ k i : ℕ,i ≤ 2*k+6 →
      (((2*(i+1)+2).factorial:ℕ):ℝ)*secK ν L (Real.sqrt 2) (gibbsRb Cg i) i ≤
        Real.exp (C2*((k:ℝ)+1)^5))
    (hn : 0<n) (hε' : ε ≤ L/Real.sqrt n)
    (decay : ∀ u ∈ Set.Icc (0:ℝ) n,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    {k i m : ℕ} (hi : i ≤ 2*k+4)
    (hm : (⌈10*(k:ℝ)+1000*Real.log (2+Real.log n)⌉₊:ℝ) ≤ m+1)
    (hlog : 20*(C1*((k:ℝ)+1)^5) ≤ Real.log n)
    (small : ε*Real.exp (Cg*(((2*(m+1):ℕ):ℝ)+1)^4) ≤ 1/10)
    (hεN : 6*(ε/ν^4)*(((2*(m+1))^2:ℕ):ℝ) ≤ 1)
    (x : PS (2*(m+1)))
    (xc : (k : ℕ) → SlotArray J (2*k+2)) (hxc : ∀ k,SlotSymmetric (xc k))
    (exc : ∀ k (hk : k ≤ m),(O U (xc k)).val=((GR m ⟨k+1,by omega⟩ x : PS (2*(m+1))) : H)) :
    dRead U (WithLp.toLp 2 (xc (i+1)) : Ten J (2*(i+1)+2)) ≤
      (‖x‖+‖PW m (ContinuousLinearMap.adjoint (KG (m+1)) x)‖)*
        ((Real.sqrt n)⁻¹*Real.exp ((Real.log (15+physRowConst ν^2*Real.sqrt 2)+2*C1)*((k:ℝ)+1)^5)) := by
  have h1 := fun (y : PS (2*(m+1))) (hy : ‖y‖ ≤ 1) (hKx : ‖PW m (ContinuousLinearMap.adjoint (KG (m+1)) y)‖ ≤ 1)
    (xc' : (k : ℕ) → SlotArray J (2*k+2)) (hsym : ∀ k,SlotSymmetric (xc' k))
    (hex : ∀ k (hk : k ≤ m),(O U (xc' k)).val=((GR m ⟨k+1,by omega⟩ y : PS (2*(m+1))) : H)) =>
    (slab_gr_weak hν hε hs hc hL hCg hCg0 hC1 hEA hC2 hn hε' decay hi hm hlog small hεN y hy hKx xc' hsym hex 0).1
  have hA0 : 0 ≤ (Real.sqrt n)⁻¹*Real.exp ((Real.log (15+physRowConst ν^2*Real.sqrt 2)+2*C1)*((k:ℝ)+1)^5) := by
    positivity
  generalize (Real.sqrt n)⁻¹*Real.exp ((Real.log (15+physRowConst ν^2*Real.sqrt 2)+2*C1)*((k:ℝ)+1)^5)=A at h1 hA0 ⊢
  obtain ⟨lam,hlamd⟩ : ∃ lam,lam=‖x‖+‖PW m (ContinuousLinearMap.adjoint (KG (m+1)) x)‖ := ⟨_,rfl⟩
  rw [← hlamd]
  have hl0 : 0 ≤ lam := by rw [hlamd]; positivity
  refine le_of_forall_pos_lt_add fun t ht => ?_
  have htA : 0 < t/(A+1) := by positivity
  have hlt : 0 < lam+t/(A+1) := by linarith
  set q := lam+t/(A+1) with hqd
  set y : PS (2*(m+1)) := q⁻¹ • x with hyd
  have hy : ‖y‖ ≤ 1 := by
    rw [hyd,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.2 hlt),inv_mul_le_iff₀ hlt]
    have := norm_nonneg (PW m (ContinuousLinearMap.adjoint (KG (m+1)) x))
    linarith
  have hKx : ‖PW m (ContinuousLinearMap.adjoint (KG (m+1)) y)‖ ≤ 1 := by
    rw [hyd,map_smul,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.2 hlt),inv_mul_le_iff₀ hlt]
    have := norm_nonneg x
    linarith
  have hsym : ∀ k,SlotSymmetric (q⁻¹ • xc k) := fun k p t => by
    simp only [Pi.smul_apply,smul_eq_mul]; rw [hxc k p t]
  have hex : ∀ k (hk : k ≤ m),(O U (q⁻¹ • xc k)).val=((GR m ⟨k+1,by omega⟩ y : PS (2*(m+1))) : H) := by
    intro k hk
    rw [slot_observable_scale,hyd,map_smul,Submodule.coe_smul,Submodule.coe_smul,← exc k hk]
  have h1 := h1 y hy hKx (fun k => q⁻¹ • xc k) hsym hex
  have e : (WithLp.toLp 2 (xc (i+1)) : Ten J (2*(i+1)+2))=q • (WithLp.toLp 2 (q⁻¹ • xc (i+1)) : Ten J (2*(i+1)+2)) := by
    rw [WithLp.toLp_smul,smul_smul,mul_inv_cancel₀ hlt.ne',one_smul]
  rw [e]
  refine lt_of_le_of_lt (dRead_smul_le (n:=n) (M:=M) _ _ _) ?_
  rw [abs_of_pos hlt]
  calc q*dRead U (WithLp.toLp 2 (q⁻¹ • xc (i+1)) : Ten J (2*(i+1)+2)) ≤ q*A := mul_le_mul_of_nonneg_left h1 hlt.le
    _ = lam*A+t*(A/(A+1)) := by rw [hqd]; field_simp
    _ < lam*A+t := by
        have : A/(A+1) < 1 := (div_lt_one (by linarith)).2 (by linarith)
        nlinarith

end
end SlabHeat3D
