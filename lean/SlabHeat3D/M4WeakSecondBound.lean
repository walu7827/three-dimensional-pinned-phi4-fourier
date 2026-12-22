import SlabHeat3D.M4WeakSecond

/-!
# M4: the second bound of le:gr-weak with the constant `e^{C(k+1)^5}`

growing.tex, le:gr-weak, eq. (gr-weak): `|⟨x,O_j𝖢_jY⟩|≤n^{-1/2}e^{C(k+1)^5}‖Y‖_j`
for even `4≤j≤4k+12`. `second_slab` gives `j!‖Y‖n^{-1/2}K_i`; here the
factorial and `K_i` (with the Gibbs constant `r̄_i` and the coefficient norms
`√2`) are absorbed into `e^{C_2(k+1)^5}` (`second_C2_exists`), and the
parameters are those of `slab_gr_weak_first`.
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor
open scoped BigOperators Matrix InnerProductSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem factorial_growth : ExpGrowth fun i : ℕ => (((2*(i+1)+2).factorial:ℕ):ℝ) := by
  refine ⟨4,by norm_num,fun i => ⟨by positivity,?_⟩⟩
  set a : ℕ := 2*(i+1)+2
  have ha : (a:ℝ)=2*((i:ℝ)+2) := by simp only [a]; push_cast; ring
  have h1 : (((a.factorial:ℕ)):ℝ) ≤ (a:ℝ)^a := by exact_mod_cast Nat.factorial_le_pow a
  have h2 : (a:ℝ)^a ≤ Real.exp ((a:ℝ)*a) := by
    rw [← Real.exp_one_rpow]
    calc (a:ℝ)^a ≤ (Real.exp (a:ℝ))^a :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) ((le_add_of_nonneg_right zero_le_one).trans
            (Real.add_one_le_exp _)) a
      _ = _ := by rw [← Real.exp_nat_mul, Real.exp_one_rpow]
  refine h1.trans (h2.trans (Real.exp_le_exp.mpr ?_))
  rw [ha]
  have : (1:ℝ) ≤ (i:ℝ)+2 := ExpGrowth.two_le i
  nlinarith [pow_le_pow_left₀ zero_le_one this 2]

/-- **The choice of `C_2`**: it depends on `ν,L,C_g` only. -/
theorem second_C2_exists {ν L Cg : ℝ} (hν : 0<ν) (hL : 0 ≤ L) (hCg : 0 ≤ Cg) :
    ∃ C2 : ℝ,0<C2 ∧ ∀ k i : ℕ,i ≤ 2*k+6 →
      (((2*(i+1)+2).factorial:ℕ):ℝ)*secK ν L (Real.sqrt 2) (gibbsRb Cg i) i ≤
        Real.exp (C2*((k:ℝ)+1)^5) := by
  have hR1 := raiseCost_growth (ν:=ν) (g:=fun i => 2*i+1) (fun i => show 2*i+1 ≤ 8*i+16 by omega)
  have hR2 := raiseCost_growth (ν:=ν) (g:=fun i => 2*i+2+1) (fun i => show 2*i+2+1 ≤ 8*i+16 by omega)
  have hF := (fact_growth).sqrt
  have hN := card_growth
  have hG := gibbsRb_growth hCg
  have hf := factorial_growth
  have hP : 0 ≤ physRowConst ν := physRowConst_nonneg ν
  have hlb : 0 ≤ legB ν := Real.sqrt_nonneg _
  have h2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hS : ExpGrowth fun i => secK ν L (Real.sqrt 2) (gibbsRb Cg i) i := by
    unfold secK
    egrow
  obtain ⟨C1,hC1,h⟩ := weak_absorb (ExpGrowth.mul hf hS) hL
  refine ⟨C1,hC1,fun k i hi => ?_⟩
  have := h k i 0 hi
  simp only [add_zero,pow_zero,mul_one] at this
  have hnn : 0 ≤ (((2*(i+1)+2).factorial:ℕ):ℝ)*secK ν L (Real.sqrt 2) (gibbsRb Cg i) i :=
    (ExpGrowth.mul hf hS |>.choose_spec.2 i).1
  have e : Real.exp (C1*((k:ℝ)+1)^5/2) ≤ Real.exp (C1*((k:ℝ)+1)^5) :=
    Real.exp_le_exp.mpr (by have : 0 ≤ C1*((k:ℝ)+1)^5 := by positivity
                            linarith)
  nlinarith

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

include hs in
/-- **The second bound of le:gr-weak on the slab** (for the Lean test `y`,
the paper's `Θx`): `|⟨y,O_j𝖢_j^*Y⟩|≤n^{-1/2}e^{C_2(k+1)^5}‖Y‖` at degree
`j=2(i+1)+2≤4k+12`, with the parameters of `slab_gr_weak_first`. -/
theorem slab_gr_weak_second {L Cg C2 : ℝ} (hL : 0 ≤ L)
    (hCg : diagonalExponent ν 1 ≤ Cg) (hCg0 : 0 ≤ Cg)
    (hC2 : ∀ k i : ℕ,i ≤ 2*k+6 →
      (((2*(i+1)+2).factorial:ℕ):ℝ)*secK ν L (Real.sqrt 2) (gibbsRb Cg i) i ≤
        Real.exp (C2*((k:ℝ)+1)^5))
    (hn : 0<n) (hε' : ε ≤ L/Real.sqrt n)
    {k i m : ℕ} (hi : i ≤ 2*k+4)
    (hm : (⌈10*(k:ℝ)+1000*Real.log (2+Real.log n)⌉₊:ℝ) ≤ m+1)
    (small : ε*Real.exp (Cg*(((2*(m+1):ℕ):ℝ)+1)^4) ≤ 1/10)
    (hεN : 6*(ε/ν^4)*(((2*(m+1))^2:ℕ):ℝ) ≤ 1)
    (y : PS (2*(m+1))) (hy : ‖y‖ ≤ 1)
    (hKW : ∀ l : Fin (m+2),2 ≤ (l:ℕ) → (l:ℕ) ≤ m → ‖((GR m l (KG (m+1) y) : PS (2*(m+1))) : H)‖ ≤ 1)
    (x : (k : ℕ) → SlotArray J (2*k+2)) (hx : ∀ k,SlotSymmetric (x k))
    (ex : ∀ k (hk : k ≤ m),(O U (x k)).val=((GR m ⟨k+1,by omega⟩ y : PS (2*(m+1))) : H))
    (Y : Ten J (2*(i+1)+2)) :
    |⟪(O U (cSum (energyDriftMatrix U) Y).ofLp).val,(y : H)⟫_ℝ| ≤
      (Real.sqrt n)⁻¹*Real.exp (C2*((k:ℝ)+1)^5)*‖Y‖ := by
  have hnr : (1:ℝ) ≤ n := by exact_mod_cast hn
  -- `m` is large
  have him : i+3 ≤ m+1 := by
    have hlogn : 0 ≤ Real.log n := Real.log_nonneg hnr
    have h1 : Real.log 2 ≤ Real.log (2+Real.log n) := Real.log_le_log (by norm_num) (by linarith)
    have h2 : (1:ℝ)/2 ≤ Real.log 2 := by
      have := Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<2 by norm_num); norm_num at this ⊢; linarith
    have h3 := Nat.le_ceil (10*(k:ℝ)+1000*Real.log (2+Real.log n))
    have : (i:ℝ)+3 ≤ (m:ℝ)+1 := by
      have : (i:ℝ) ≤ 2*k+4 := by exact_mod_cast hi
      have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    exact_mod_cast this
  -- the Gibbs estimates
  have est : ∀ (q b : ℕ),q+1 ≤ b → b ≤ 2*(m+1) → ∃ (O₁ : symmetricTensors J (q+1) →ₗ[ℂ] (Phase n M → ℂ))
      (E : _) (Q : _),DiagonalGradeEstimate U ν 1 ε (Real.exp (Cg*((b:ℝ)+1)^4)) O₁ E Q := by
    intro q b hqb hb
    have sm : ε*Real.exp (Cg*((b:ℝ)+1)^4) ≤ 1/10 := by
      refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hε) small
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ 4) hCg0
      have : (b:ℝ) ≤ ((2*(m+1):ℕ):ℝ) := by exact_mod_cast hb
      linarith
    exact diagonal_drift_second_line (k:=q) hν zero_le_one hε hs hqb hCg sm
  have hrS : ∀ b : ℕ,b ≤ 2*(m+1) → ε*Real.exp (Cg*((b:ℝ)+1)^4) ≤ 1/10 := by
    intro b hb
    have : (b:ℝ) ≤ ((2*(m+1):ℕ):ℝ) := by exact_mod_cast hb
    refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hε) small
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 4) hCg0
  have hnorm : ∀ k' ≤ m,‖(WithLp.toLp 2 (x k') : Ten J (2*k'+2))‖ ≤ Real.sqrt 2 := by
    intro k' hk'
    obtain ⟨O₁,E,Q,hD⟩ := est (2*k'+1) (2*k'+2) le_rfl (by omega)
    have hc := coef_norm_le hν zero_le_one hε hD ((hrS _ (by omega)).trans (by norm_num)) (hx k')
    rw [ex k' hk'] at hc
    have hg := grV_norm_le hν zero_le_one hε m ⟨k'+1,by omega⟩ y
    have : ‖((GR m ⟨k'+1,by omega⟩ y : PS (2*(m+1))) : H)‖ ≤ 1 := hg.trans hy
    calc _ ≤ _ := hc
      _ ≤ Real.sqrt 2*1 := mul_le_mul_of_nonneg_left this (Real.sqrt_nonneg _)
      _ = _ := mul_one _
  obtain ⟨O₁,E,Q,hD⟩ := est (2*(i+1)+1) (2*(i+1)+2) le_rfl (by omega)
  obtain ⟨O₂,E₂,Q₂,hD₂⟩ := est (2*(i+2)+1) (2*(i+2)+2) le_rfl (by omega)
  have hεN' : 6*(ε/ν^4)*(pairs (2*(i+1)+2)).card ≤ 1 := by
    have hc : (pairs (2*(i+1)+2)).card ≤ (2*(m+1))^2 :=
      card_pairs_le.trans (Nat.pow_le_pow_left (by omega) 2)
    have : ((pairs (2*(i+1)+2)).card:ℝ) ≤ (((2*(m+1))^2:ℕ):ℝ) := by exact_mod_cast hc
    have h0 : 0 ≤ 6*(ε/ν^4) := by positivity
    exact (mul_le_mul_of_nonneg_left this h0).trans hεN
  have hKy' : ‖((GR m ⟨i+2,by omega⟩ (KG (m+1) y) : PS (2*(m+1))) : H)‖ ≤ 1 :=
    hKW ⟨i+2,by omega⟩ (by simp only; omega) (by simp only; omega)
  have h := second_slab hν hε hs hn him y (r:=gibbsRb Cg i) (L:=L) (X:=Real.sqrt 2)
    (Real.exp_pos _).le (Real.exp_pos _).le hL (Real.sqrt_nonneg _) hD hD₂ hεN'
    (hrS _ (by omega)) (hrS _ (by omega)) hε' (hx i) (ex i (by omega)) (hx (i+1)) (ex (i+1) (by omega))
    (hx (i+2)) (ex (i+2) (by omega)) (hnorm i (by omega)) (hnorm (i+1) (by omega)) (hnorm (i+2) (by omega))
    hKy' Y
  refine h.trans ?_
  have hc := hC2 k i (by omega)
  have s0 : 0 ≤ (Real.sqrt n)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hY := norm_nonneg Y
  calc (((2*(i+1)+2).factorial:ℕ):ℝ)*‖Y‖*((Real.sqrt n)⁻¹*secK ν L (Real.sqrt 2) (gibbsRb Cg i) i)
      = (Real.sqrt n)⁻¹*((((2*(i+1)+2).factorial:ℕ):ℝ)*secK ν L (Real.sqrt 2) (gibbsRb Cg i) i)*‖Y‖ := by
        ring
    _ ≤ (Real.sqrt n)⁻¹*Real.exp (C2*((k:ℝ)+1)^5)*‖Y‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc s0) hY

end

end SlabHeat3D
