import SlabHeat3D.M4WeakFirst
import SlabHeat3D.M4WeakCoef
import SlabHeat3D.M4WeakAbsorb
import SlabHeat3D.M4WeakParams
import SlabHeat3D.DiagonalDriftSecondLine

/-!
# M4: the first bound of le:gr-weak

growing.tex, le:gr-weak: "For even `4≤j≤4k+12`, `d_j(x)≤n^{-1/2}e^{C(k+1)^5}`".
Proof: "Let `E_i=exp(C_0(i+3)^4)` bound the Gram, inverse Gram and action
constants of Lemmas graded and budget at degree `i`; the smallness condition
`εE_{d_*+3}=o(1)` holds … use at degree `i=j+2h'` the parameters
`A_i=C_1(k+1)^5(11/10)^{h'}` … up to the last index with `A_i≤L_n/4`."

* `gibbsRb` — the Gibbs constant `r̄_i=exp(C_g(2i+5)^4)` at degree `2i+4`
  (`diagonal_drift_second_line` with `b=2i+4`);
* `weak_C1_exists` — one `C_1≥1`, depending on `ν,C,L,C_g` only, with
  `E_{i_0+h}(2+L)≤exp(C_1(k+1)^5(11/10)^h/2)` for `i_0≤2k+6`
  (`weakE_growth`, `weak_absorb`);
* `slab_gr_weak_first` — for a test `y∈V_{2(m+1)}` with `‖y‖≤1`, `‖𝒦y‖≤1`,
  `m+1≥⌈10k+1000log(2+log n)⌉`, `20C_1(k+1)^5≤log n` and the smallness of
  `ε`: `d_{2i_0+4}(x)≤n^{-1/2}exp((log(15+√2P²)+2C_1)(k+1)^5)` for every
  `i_0≤2k+4`.
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor
open scoped BigOperators Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The Gibbs constant at degree `2i+4`, `exp(C_g(2i+5)^4)`. -/
def gibbsRb (Cg : ℝ) (i : ℕ) : ℝ := Real.exp (Cg*(((2*(i+1)+2:ℕ):ℝ)+1)^4)

theorem gibbsRb_mono {Cg : ℝ} (hCg : 0 ≤ Cg) : Monotone (gibbsRb Cg) := by
  intro a b hab
  unfold gibbsRb
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ hCg
  have : ((2*(a+1)+2:ℕ):ℝ) ≤ ((2*(b+1)+2:ℕ):ℝ) := by exact_mod_cast (by omega : 2*(a+1)+2 ≤ 2*(b+1)+2)
  exact pow_le_pow_left₀ (by positivity) (by linarith) 4

theorem gibbsRb_growth {Cg : ℝ} (hCg : 0 ≤ Cg) : ExpGrowth (gibbsRb Cg) := by
  refine ExpGrowth.expOf (c:=Cg*40) (by positivity) fun i => ?_
  have hi : (0:ℝ) ≤ i := Nat.cast_nonneg i
  have e : (((2*(i+1)+2:ℕ):ℝ)+1)^4 ≤ 40*((i:ℝ)+2)^4 := by
    have b : ((2*(i+1)+2:ℕ):ℝ)+1 ≤ (5/2)*((i:ℝ)+2) := by push_cast; linarith
    have := pow_le_pow_left₀ (by positivity) b 4
    calc _ ≤ ((5/2)*((i:ℝ)+2))^4 := this
      _ = (625/16)*((i:ℝ)+2)^4 := by ring
      _ ≤ _ := by nlinarith [pow_nonneg (show (0:ℝ) ≤ (i:ℝ)+2 by positivity) 4]
  calc Cg*(((2*(i+1)+2:ℕ):ℝ)+1)^4 ≤ Cg*(40*((i:ℝ)+2)^4) := mul_le_mul_of_nonneg_left e hCg
    _ = _ := by ring

/-- **The choice of `C_1`**: it depends on `ν,C,L,C_g` only. -/
theorem weak_C1_exists {ν C L Cg : ℝ} (hν : 0<ν) (hc : 0<C) (hL : 0 ≤ L) (hCg : 0 ≤ Cg) :
    ∃ C1 : ℝ,1 ≤ C1 ∧ ∀ k i0 h : ℕ,i0 ≤ 2*k+6 →
      weakE ν C L (gibbsRb Cg (i0+h+1)) (Real.sqrt 2) (i0+h)*(2+L) ≤
        Real.exp (C1*((k:ℝ)+1)^5*(11/10:ℝ)^h/2) := by
  have hg := weakE_growth (L:=L) hν hc (ExpGrowth.shift (gibbsRb_growth hCg) 1)
    (ExpGrowth.const (c:=Real.sqrt 2) (Real.sqrt_nonneg _))
  obtain ⟨C1,hC1,h⟩ := weak_absorb hg hL
  refine ⟨max C1 1,le_max_right _ _,fun k i0 h' hi => (h k i0 h' hi).trans (Real.exp_le_exp.mpr ?_)⟩
  have : 0 ≤ ((k:ℝ)+1)^5*(11/10:ℝ)^h'/2 := by positivity
  have e : C1*((k:ℝ)+1)^5*(11/10:ℝ)^h'/2=C1*(((k:ℝ)+1)^5*(11/10:ℝ)^h'/2) := by ring
  have e' : max C1 1*((k:ℝ)+1)^5*(11/10:ℝ)^h'/2=max C1 1*(((k:ℝ)+1)^5*(11/10:ℝ)^h'/2) := by ring
  rw [e,e']
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) this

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
/-- **The first bound of le:gr-weak on the slab.** -/
theorem slab_gr_weak_first {C L Cg C1 : ℝ} (hc : 0<C) (hL : 0 ≤ L)
    (hCg : diagonalExponent ν 1 ≤ Cg) (hCg0 : 0 ≤ Cg) (hC1 : 1 ≤ C1)
    (hEA : ∀ k i0 h : ℕ,i0 ≤ 2*k+6 →
      weakE ν C L (gibbsRb Cg (i0+h+1)) (Real.sqrt 2) (i0+h)*(2+L) ≤
        Real.exp (C1*((k:ℝ)+1)^5*(11/10:ℝ)^h/2))
    (hn : 0<n) (hε' : ε ≤ L/Real.sqrt n)
    (decay : ∀ u ∈ Set.Icc (0:ℝ) n,positionMaximum U U⁻¹ u≤C*(1+u)^(-((7:ℝ)/6)))
    {k i0 m : ℕ} (hi0 : i0 ≤ 2*k+4)
    (hm : (⌈10*(k:ℝ)+1000*Real.log (2+Real.log n)⌉₊:ℝ) ≤ m+1)
    (hlog : 20*(C1*((k:ℝ)+1)^5) ≤ Real.log n)
    (small : ε*Real.exp (Cg*(((2*(m+1):ℕ):ℝ)+1)^4) ≤ 1/10)
    (hεN : 6*(ε/ν^4)*(((2*(m+1))^2:ℕ):ℝ) ≤ 1)
    (y : PS (2*(m+1))) (hy : ‖y‖ ≤ 1)
    (hKW : ∀ l : Fin (m+2),2 ≤ (l:ℕ) → (l:ℕ) ≤ m → ‖((GR m l (KG (m+1) y) : PS (2*(m+1))) : H)‖ ≤ 1)
    (x : (k : ℕ) → SlotArray J (2*k+2)) (hx : ∀ k,SlotSymmetric (x k))
    (ex : ∀ k (hk : k ≤ m),(O U (x k)).val=((GR m ⟨k+1,by omega⟩ y : PS (2*(m+1))) : H)) :
    dRead U (WithLp.toLp 2 (x (i0+1)) : Ten J (2*(i0+1)+2)) ≤
      (Real.sqrt n)⁻¹*Real.exp ((Real.log (15+physRowConst ν^2*Real.sqrt 2)+2*C1)*((k:ℝ)+1)^5) := by
  set A0 := C1*((k:ℝ)+1)^5 with hA0def
  have hk1 : (1:ℝ) ≤ ((k:ℝ)+1)^5 := one_le_pow₀ (by have := (Nat.cast_nonneg k : (0:ℝ) ≤ k); linarith)
  have hA1 : 1 ≤ 4*A0 := by nlinarith
  have hnr : (1:ℝ) ≤ n := by exact_mod_cast hn
  -- the number of steps
  obtain ⟨HH,hH1,hHle,hHfin,hHcount⟩ := weak_params hA1 (show 20*A0 ≤ Real.log n from hlog)
  have hfin : Real.exp (5*A0-5*(A0*(11/10)^HH)) ≤ (n:ℝ)⁻¹ := by
    rw [Real.exp_neg,Real.exp_log (by linarith)] at hHfin; exact hHfin
  -- all degrees stay inside `V_{2(m+1)}`
  have hHm : i0+HH+2 ≤ m+1 := by
    have hlogn : 0 ≤ Real.log n := Real.log_nonneg hnr
    have hc' : ((HH-1:ℕ):ℝ) ≤ 20*Real.log (2+Real.log n) := by
      rw [Nat.cast_sub hH1]; push_cast; linarith
    have hj : ((2*i0+4:ℕ):ℝ) ≤ 4*(k:ℝ)+12 := by
      have : 2*i0+4 ≤ 4*k+12 := by omega
      exact_mod_cast this
    have w := weak_degree_in_W (Nat.cast_nonneg k) hlogn hj hc'
    have : ((2*i0+4:ℕ):ℝ)+2*(((HH-1:ℕ):ℝ)+1) ≤ 2*((m:ℝ)+1)-2 := by linarith
    have : (2*i0+4+2*(HH-1+1):ℕ) ≤ 2*(m+1)-2 := by
      have h2 : ((2*i0+4+2*(HH-1+1):ℕ):ℝ) ≤ ((2*(m+1)-2:ℕ):ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast at this ⊢; linarith
      exact_mod_cast h2
    omega
  -- the Gibbs estimates at every degree up to `2(m+1)`
  have est : ∀ (q b : ℕ),q+1 ≤ b → b ≤ 2*(m+1) → ∃ (O₁ : symmetricTensors J (q+1) →ₗ[ℂ] (Phase n M → ℂ))
      (E : _) (Q : _),DiagonalGradeEstimate U ν 1 ε (Real.exp (Cg*((b:ℝ)+1)^4)) O₁ E Q := by
    intro q b hqb hb
    have sm : ε*Real.exp (Cg*((b:ℝ)+1)^4) ≤ 1/10 := by
      refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hε) small
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ 4) hCg0
      have : (b:ℝ) ≤ ((2*(m+1):ℕ):ℝ) := by exact_mod_cast hb
      linarith
    exact diagonal_drift_second_line (k:=q) hν zero_le_one hε hs hqb hCg sm
  have hrS : ∀ b : ℕ,b ≤ 2*(m+1) → ε*Real.exp (Cg*((b:ℝ)+1)^4) ≤ 1/2 := by
    intro b hb
    have : (b:ℝ) ≤ ((2*(m+1):ℕ):ℝ) := by exact_mod_cast hb
    have e := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (show (b:ℝ)+1 ≤ ((2*(m+1):ℕ):ℝ)+1 by linarith) 4) hCg0)) hε
    linarith
  have hDg : ∀ i : ℕ,i ≤ i0+HH → ∃ (r : ℝ)
      (O₁ : symmetricTensors J (2*(i+1)+1+1) →ₗ[ℂ] (Phase n M → ℂ)) (E : _)
      (Q : _),DiagonalGradeEstimate U ν 1 ε r O₁ E Q ∧ 0 ≤ r ∧ r ≤ gibbsRb Cg i := by
    intro i hi
    obtain ⟨O₁,E,Q,hD⟩ := est (2*(i+1)+1) (2*(i+1)+2) le_rfl (by omega)
    exact ⟨_,O₁,E,Q,hD,(Real.exp_pos _).le,le_rfl⟩
  -- the coefficient norms
  have hnorm : ∀ k' ≤ m,‖(WithLp.toLp 2 (x k') : Ten J (2*k'+2))‖ ≤ Real.sqrt 2 := by
    intro k' hk'
    obtain ⟨O₁,E,Q,hD⟩ := est (2*k'+1) (2*k'+2) le_rfl (by omega)
    have hc := coef_norm_le hν zero_le_one hε hD (hrS _ (by omega)) (hx k')
    rw [ex k' hk'] at hc
    have hg := grV_norm_le hν zero_le_one hε m ⟨k'+1,by omega⟩ y
    have : ‖((GR m ⟨k'+1,by omega⟩ y : PS (2*(m+1))) : H)‖ ≤ 1 := hg.trans hy
    calc _ ≤ _ := hc
      _ ≤ Real.sqrt 2*1 := mul_le_mul_of_nonneg_left this (Real.sqrt_nonneg _)
      _ = _ := mul_one _
  have hK : ∀ k' (hk : k'+1 ≤ m),1 ≤ k' → ‖((GR m ⟨k'+1,by omega⟩ (KG (m+1) y) : PS (2*(m+1))) : H)‖ ≤ Real.sqrt 2 := by
    intro k' hk h1k
    have h1 : (1:ℝ) ≤ Real.sqrt 2 := by rw [Real.one_le_sqrt]; norm_num
    exact (hKW ⟨k'+1,by omega⟩ (by simp only; omega) (by simp only; omega)).trans h1
  have hεN' : ∀ i,i ≤ i0+HH → 6*(ε/ν^4)*(pairs (2*(i+1)+2)).card ≤ 1 := by
    intro i hi
    have hc : (pairs (2*(i+1)+2)).card ≤ (2*(m+1))^2 :=
      card_pairs_le.trans (Nat.pow_le_pow_left (by omega) 2)
    have : ((pairs (2*(i+1)+2)).card:ℝ) ≤ (((2*(m+1))^2:ℕ):ℝ) := by exact_mod_cast hc
    have h0 : 0 ≤ 6*(ε/ν^4) := by positivity
    exact (mul_le_mul_of_nonneg_left this h0).trans hεN
  have hEA' : ∀ h' < HH,weakE ν C L (gibbsRb Cg (i0+h'+1)) ((fun _ : ℕ => Real.sqrt 2) (i0+h'+2)) (i0+h')*(2+L) ≤
      Real.exp (A0*(11/10)^h'/2) := by
    intro h' _
    have := hEA k i0 h' (by omega)
    simp only [hA0def]
    exact this
  have hmain := slab_weak_first hν hε hs hHm y x hx ex (gibbsRb_mono hCg0) hDg hεN' hc decay hn
    (X:=fun _ => Real.sqrt 2) (fun _ _ _ => le_rfl) (fun _ => Real.sqrt_nonneg _) hL hε' hA1 hEA' hnorm hK hfin
  refine hmain.trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.sqrt_nonneg _)))
  -- `15e^{2A_0}+√2P² ≤ exp((log(15+√2P²)+2C_1)(k+1)^5)`
  set P := physRowConst ν^2*Real.sqrt 2
  have hP : 0 ≤ P := mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  have hA0 : 0 ≤ A0 := by positivity
  have e1 : (1:ℝ) ≤ Real.exp (2*A0) := Real.one_le_exp (by positivity)
  have hl : 0 ≤ Real.log (15+P) := Real.log_nonneg (by linarith)
  calc 15*Real.exp (2*A0)+physRowConst ν^2*Real.sqrt 2 ≤ (15+P)*Real.exp (2*A0) := by
        simp only [P]; nlinarith
    _ = Real.exp (Real.log (15+P)+2*A0) := by rw [Real.exp_add,Real.exp_log (by linarith)]
    _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have : Real.log (15+P) ≤ Real.log (15+P)*((k:ℝ)+1)^5 := le_mul_of_one_le_right hl hk1
        simp only [hA0def]; nlinarith

end

end SlabHeat3D
