import SlabHeat3D.M4WeakRead

/-!
# M4: the growth of `E_i` in le:gr-weak

growing.tex, proof of le:gr-weak: "Let `E_i` be the constant … the constants
of the descent grow at most like `exp(C(i+1)^4)`", so that `A_0=C_1(k+1)^5`
absorbs `log E_i`. `ExpGrowth f` says `0≤f_i≤exp(K(i+2)^4)` for one `K`.
It is stable under sums, products, squares, square roots and shifts. The rate
`rateB` is quadratic in the number of pairs `N_i≤(2i+4)^2`, so it is
`O((i+2)^4)` (`restB_growth`). If the Gibbs constants `rb_i` and the norm
bounds `X_i` grow in this way, so does `E_i` (`weakE_growth`).
-/

namespace SlabHeat3D
open Matrix Finset Function FiniteMin Tensor
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- `0≤f_i≤exp(K(i+2)^4)`. -/
def ExpGrowth (f : ℕ → ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ i : ℕ, 0 ≤ f i ∧ f i ≤ Real.exp (K*((i:ℝ)+2)^4)

namespace ExpGrowth

theorem two_le (i : ℕ) : 1 ≤ (i:ℝ)+2 := by have := (Nat.cast_nonneg i : (0:ℝ) ≤ i); linarith

theorem m_ge (i : ℕ) : 1 ≤ ((i:ℝ)+2)^4 := one_le_pow₀ (two_le i)

theorem of_le {f : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, 0 ≤ f i ∧ f i ≤ c*((i:ℝ)+2)^4) :
    ExpGrowth f :=
  ⟨c,hc,fun i => ⟨(h i).1,(h i).2.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))⟩⟩

theorem const {c : ℝ} (hc : 0 ≤ c) : ExpGrowth fun _ => c :=
  of_le hc fun i => ⟨hc,le_mul_of_one_le_right hc (m_ge i)⟩

theorem add {f g : ℕ → ℝ} (hf : ExpGrowth f) (hg : ExpGrowth g) : ExpGrowth fun i => f i+g i := by
  obtain ⟨A,hA,hf⟩ := hf
  obtain ⟨B,hB,hg⟩ := hg
  refine ⟨A+B+1,by linarith,fun i => ⟨add_nonneg (hf i).1 (hg i).1,?_⟩⟩
  have hm := m_ge i
  set m := ((i:ℝ)+2)^4
  have e1 : Real.exp (A*m) ≤ Real.exp ((A+B)*m) := Real.exp_le_exp.mpr (by nlinarith)
  have e2 : Real.exp (B*m) ≤ Real.exp ((A+B)*m) := Real.exp_le_exp.mpr (by nlinarith)
  have e3 : (2:ℝ) ≤ Real.exp m := by linarith [Real.add_one_le_exp m]
  have e4 : Real.exp ((A+B+1)*m)=Real.exp ((A+B)*m)*Real.exp m := by rw [← Real.exp_add]; ring_nf
  have hp := Real.exp_pos ((A+B)*m)
  rw [e4]
  nlinarith [(hf i).2,(hg i).2]

theorem mul {f g : ℕ → ℝ} (hf : ExpGrowth f) (hg : ExpGrowth g) : ExpGrowth fun i => f i*g i := by
  obtain ⟨A,hA,hf⟩ := hf
  obtain ⟨B,hB,hg⟩ := hg
  refine ⟨A+B,by linarith,fun i => ⟨mul_nonneg (hf i).1 (hg i).1,?_⟩⟩
  calc f i*g i ≤ Real.exp (A*((i:ℝ)+2)^4)*Real.exp (B*((i:ℝ)+2)^4) :=
        mul_le_mul (hf i).2 (hg i).2 (hg i).1 (Real.exp_pos _).le
    _ = Real.exp ((A+B)*((i:ℝ)+2)^4) := by rw [← Real.exp_add]; ring_nf

theorem sq {f : ℕ → ℝ} (hf : ExpGrowth f) : ExpGrowth fun i => f i^2 := by
  obtain ⟨K,hK,h⟩ := mul hf hf
  exact ⟨K,hK,fun i => by show 0 ≤ f i^2 ∧ f i^2 ≤ _; rw [pow_two]; exact h i⟩

theorem sqrt {f : ℕ → ℝ} (hf : ExpGrowth f) : ExpGrowth fun i => Real.sqrt (f i) := by
  obtain ⟨K,hK,h⟩ := hf
  refine ⟨K,hK,fun i => ⟨Real.sqrt_nonneg _,?_⟩⟩
  have h1 : 1 ≤ Real.exp (K*((i:ℝ)+2)^4) := Real.one_le_exp (mul_nonneg hK (by positivity))
  calc Real.sqrt (f i) ≤ Real.sqrt (Real.exp (K*((i:ℝ)+2)^4)^2) :=
        Real.sqrt_le_sqrt ((h i).2.trans (by nlinarith))
    _ = _ := Real.sqrt_sq (Real.exp_pos _).le

theorem div {f : ℕ → ℝ} {c : ℝ} (hf : ExpGrowth f) (hc : 1 ≤ c) : ExpGrowth fun i => f i/c := by
  obtain ⟨K,hK,h⟩ := hf
  exact ⟨K,hK,fun i => ⟨div_nonneg (h i).1 (by linarith),(div_le_self (h i).1 hc).trans (h i).2⟩⟩

theorem expOf {g : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, g i ≤ c*((i:ℝ)+2)^4) :
    ExpGrowth fun i => Real.exp (g i) :=
  ⟨c,hc,fun i => ⟨(Real.exp_pos _).le,Real.exp_le_exp.mpr (h i)⟩⟩

theorem natCast {g : ℕ → ℕ} (hg : ∀ i, g i ≤ 8*i+16) : ExpGrowth fun i => ((g i:ℕ):ℝ) := by
  refine of_le (c:=8) (by norm_num) fun i => ⟨Nat.cast_nonneg _,?_⟩
  have h1 : ((g i:ℕ):ℝ) ≤ 8*((i:ℝ)+2) := by
    have := (Nat.cast_le (α:=ℝ)).mpr (hg i); push_cast at this; linarith
  have h2 : (i:ℝ)+2 ≤ ((i:ℝ)+2)^4 := le_self_pow₀ (two_le i) (by norm_num)
  linarith

theorem shift {f : ℕ → ℝ} (hf : ExpGrowth f) (s : ℕ) : ExpGrowth fun i => f (i+s) := by
  obtain ⟨K,hK,h⟩ := hf
  refine ⟨K*((s:ℝ)+1)^4,by positivity,fun i => ⟨(h (i+s)).1,(h (i+s)).2.trans (Real.exp_le_exp.mpr ?_)⟩⟩
  have hi : (0:ℝ) ≤ i := Nat.cast_nonneg i
  have hs : (0:ℝ) ≤ s := Nat.cast_nonneg s
  have e : ((i+s:ℕ):ℝ)+2 ≤ ((s:ℝ)+1)*((i:ℝ)+2) := by push_cast; nlinarith
  have e4 : (((i+s:ℕ):ℝ)+2)^4 ≤ (((s:ℝ)+1)*((i:ℝ)+2))^4 := pow_le_pow_left₀ (by positivity) e 4
  rw [mul_pow] at e4
  calc K*(((i+s:ℕ):ℝ)+2)^4 ≤ K*(((s:ℝ)+1)^4*((i:ℝ)+2)^4) := mul_le_mul_of_nonneg_left e4 hK
    _ = _ := by ring

theorem mono {f g : ℕ → ℝ} (hg : ExpGrowth g) (h : ∀ i, 0 ≤ f i ∧ f i ≤ g i) : ExpGrowth f := by
  obtain ⟨K,hK,hg⟩ := hg
  exact ⟨K,hK,fun i => ⟨(h i).1,(h i).2.trans (hg i).2⟩⟩

end ExpGrowth

/-- Nonnegativity of the constants built from atoms. -/
syntax "cnn" : tactic
macro_rules
  | `(tactic| cnn) => `(tactic| first
      | positivity
      | assumption
      | (apply mul_nonneg <;> cnn)
      | (apply add_nonneg <;> cnn))

/-- Growth of an expression built from leaves in the context. -/
syntax "egrow" : tactic
macro_rules
  | `(tactic| egrow) => `(tactic| first
      | assumption
      | (refine ExpGrowth.const ?_; cnn)
      | (refine ExpGrowth.add ?_ ?_ <;> egrow)
      | (refine ExpGrowth.mul ?_ ?_ <;> egrow)
      | (refine ExpGrowth.sq ?_; egrow)
      | (refine ExpGrowth.sqrt ?_; egrow)
      | (refine ExpGrowth.div ?_ (by norm_num); egrow)
      | (refine ExpGrowth.natCast ?_; intro i; omega))

section
variable {ν C L : ℝ} (hν : 0<ν) (hc : 0<C)

/-- The number of marked pairs at degree `2i+4`. -/
theorem card_growth : ExpGrowth fun i => (((pairs (2*(i+1)+2)).card : ℕ) : ℝ) := by
  refine ExpGrowth.of_le (c:=4) (by norm_num) fun i => ⟨Nat.cast_nonneg _,?_⟩
  have h := (Nat.cast_le (α:=ℝ)).mpr (card_pairs_le (j:=2*(i+1)+2))
  push_cast at h
  have h2 : ((i:ℝ)+2)^2 ≤ ((i:ℝ)+2)^4 := pow_le_pow_right₀ (ExpGrowth.two_le i) (by norm_num)
  nlinarith

include hν in
theorem restB_growth : ExpGrowth fun i => restB ν L (pairs (2*(i+1)+2)).card := by
  have hl : 0 ≤ legB ν := Real.sqrt_nonneg _
  set a := 72*(L^2/ν^8)*legB ν
  have ha : 0 ≤ a := by positivity
  have hr : ExpGrowth fun i => Real.exp (rateB ν L (pairs (2*(i+1)+2)).card) := by
    refine ExpGrowth.expOf (c:=a*16) (by positivity) fun i => ?_
    have h := (Nat.cast_le (α:=ℝ)).mpr (card_pairs_le (j:=2*(i+1)+2))
    push_cast at h
    have h0 : (0:ℝ) ≤ ((pairs (2*(i+1)+2)).card:ℝ) := Nat.cast_nonneg _
    have h1 : ((pairs (2*(i+1)+2)).card:ℝ) ≤ 4*((i:ℝ)+2)^2 := by nlinarith
    have h2 : ((pairs (2*(i+1)+2)).card:ℝ)^2 ≤ 16*((i:ℝ)+2)^4 := by
      have := pow_le_pow_left₀ h0 h1 2; nlinarith
    unfold rateB
    have e : 2*(36*(L^2/ν^8)*((pairs (2*(i+1)+2)).card:ℝ)^2*legB ν)=a*((pairs (2*(i+1)+2)).card:ℝ)^2 := by
      simp only [a]; ring
    rw [e]
    nlinarith
  unfold restB
  egrow

theorem raiseCost_growth {g : ℕ → ℕ} (hg : ∀ i, g i ≤ 8*i+16) : ExpGrowth fun i => raiseCost ν (g i) := by
  have hG := ExpGrowth.natCast hg
  unfold raiseCost
  simp only [div_eq_mul_inv]
  egrow

theorem fact_growth : ExpGrowth fun i : ℕ => (((2*i+2+4).factorial:ℕ):ℝ)/((2*i+2+2).factorial:ℕ) := by
  refine ExpGrowth.of_le (c:=9) (by norm_num) fun i => ⟨by positivity,?_⟩
  have e : (((2*i+2+4).factorial:ℕ):ℝ)/((2*i+2+2).factorial:ℕ)=((2*i+2+4:ℕ):ℝ)*((2*i+2+3:ℕ):ℝ) := by
    rw [show 2*i+2+4=(2*i+2+3)+1 by ring,Nat.factorial_succ,show 2*i+2+3=(2*i+2+2)+1 by ring,
      Nat.factorial_succ]
    have : (((2*i+2+2).factorial:ℕ):ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  rw [e]
  push_cast
  have hi : (0:ℝ) ≤ i := Nat.cast_nonneg i
  have h2 : ((i:ℝ)+2)^2 ≤ ((i:ℝ)+2)^4 := pow_le_pow_right₀ (ExpGrowth.two_le i) (by norm_num)
  nlinarith

include hν hc in
/-- **The growth of `E_i`**: if the Gibbs constants and norm bounds grow like
`exp(K(i+2)^4)`, so does `E_i`. -/
theorem weakE_growth {rb X : ℕ → ℝ} (hrb : ExpGrowth rb) (hX : ExpGrowth X) :
    ExpGrowth fun i => weakE ν C L (rb i) (X i) i := by
  have hR := restB_growth (L:=L) hν
  have hN := card_growth
  have hF := fact_growth
  have hr1 := raiseCost_growth (ν:=ν) (g:=fun i => 2*i+2+1) (fun i => show 2*i+2+1 ≤ 8*i+16 by omega)
  have hr2 := raiseCost_growth (ν:=ν) (g:=fun i => 2*i+1) (fun i => show 2*i+1 ≤ 8*i+16 by omega)
  have hm : 0 ≤ EulerSum.mixedCost44 ν C := (EulerSum.mixed_cost_pos (ν:=ν) hc).le
  have hp : 0 ≤ physRowConst ν := physRowConst_nonneg ν
  have hQ : 0 ≤ pairQ ν C := mul_nonneg hm (Real.sqrt_nonneg _)
  have hl : 0 ≤ legB ν := Real.sqrt_nonneg _
  have hc1 : 0 ≤ readC1 ν C := by unfold readC1; cnn
  have hmr : 0 ≤ meetR ν C := mul_nonneg (Real.sqrt_nonneg _) hm
  unfold weakE c1B krB riseB
  egrow

end

end
end SlabHeat3D
