import Mathlib.Analysis.SpecificLimits.Basic

/-!
# M4: the endpoint iteration of pr:dir-energy

directional.tex, proof of Proposition pr:dir-energy:
> `E(r_1)≤1_{r_1≥T_0}qE(r_1-T_0)+C∫_{r_0'}^{r_1}χ²+η_*`, `q=(1-ξ_0/2)^4<1`,
> with zero initial data on the first short interval [...]. Iterating over
> `[0,B_*]` gives the uniform bound. Since `χ` vanishes on the second half, at
> `r_1=B_*` there are at least `⌊B_*/(2T_0)⌋` intervals that pay only `q` and
> additive errors, which gives the endpoint bound.

`dir_energy_uniform`: if `E(r)≤qE(r-T_0)+a(r)` for `T_0≤r≤B`, `E(r)≤a(r)` for
`0≤r<T_0` and `0≤a≤A` on `[0,B]`, then `E≤A/(1-q)` on `[0,B]`.
`dir_energy_tail`: if moreover `a≤η` on `(R,B]` with `R≥0`, then
`E(r)≤q^mA/(1-q)+η/(1-q)` whenever `r≤B` and `r-mT_0>R`; with `R=B/2` and
`m=⌊B/(2T_0)⌋-1` this is the endpoint bound.
-/

namespace SlabHeat3D.FiniteMin

variable {E a : ℝ → ℝ} {q A η T₀ B : ℝ}

theorem dir_energy_uniform (hq0 : 0 ≤ q) (hq1 : q < 1) (hT : 0 < T₀) (hA : 0 ≤ A)
    (hstep : ∀ r,T₀ ≤ r → r ≤ B → E r ≤ q*E (r-T₀)+a r)
    (hfirst : ∀ r,0 ≤ r → r < T₀ → E r ≤ a r) (ha : ∀ r,0 ≤ r → r ≤ B → a r ≤ A) :
    ∀ r,0 ≤ r → r ≤ B → E r ≤ A/(1-q) := by
  have h1q : 0 < 1-q := by linarith
  have hAq : A ≤ A/(1-q) := by rw [le_div_iff₀ h1q]; nlinarith
  have key : ∀ n : ℕ,∀ r,0 ≤ r → r < (n+1)*T₀ → r ≤ B → E r ≤ A/(1-q) := by
    intro n
    induction n with
    | zero =>
      intro r h0 h1 hB
      exact (hfirst r h0 (by simpa using h1)).trans ((ha r h0 hB).trans hAq)
    | succ n ih =>
      intro r h0 h1 hB
      rcases lt_or_ge r T₀ with hr|hr
      · exact (hfirst r h0 hr).trans ((ha r h0 hB).trans hAq)
      · have hprev := ih (r-T₀) (by linarith) (by push_cast at h1; linarith) (by linarith)
        have e : q*(A/(1-q))+A=A/(1-q) := by field_simp; ring
        calc E r ≤ q*E (r-T₀)+a r := hstep r hr hB
          _ ≤ q*(A/(1-q))+A := add_le_add (mul_le_mul_of_nonneg_left hprev hq0) (ha r h0 hB)
          _ = A/(1-q) := e
  intro r h0 hB
  refine key ⌊r/T₀⌋₊ r h0 ?_ hB
  have := Nat.lt_floor_add_one (r/T₀)
  rw [div_lt_iff₀ hT] at this
  exact_mod_cast this

theorem dir_energy_tail (hq0 : 0 ≤ q) (hq1 : q < 1) (hT : 0 < T₀) (hA : 0 ≤ A)
    (hstep : ∀ r,T₀ ≤ r → r ≤ B → E r ≤ q*E (r-T₀)+a r)
    (hfirst : ∀ r,0 ≤ r → r < T₀ → E r ≤ a r) (ha : ∀ r,0 ≤ r → r ≤ B → a r ≤ A)
    {R : ℝ} (hR : 0 ≤ R) (hη0 : 0 ≤ η) (hη : ∀ r,R < r → r ≤ B → a r ≤ η) (m : ℕ) :
    ∀ r ≤ B,R < r-m*T₀ → E r ≤ q^m*(A/(1-q))+η/(1-q) := by
  have h1q : 0 < 1-q := by linarith
  have hu := dir_energy_uniform hq0 hq1 hT hA hstep hfirst ha
  induction m with
  | zero =>
    intro r hB hr
    simp only [Nat.cast_zero,zero_mul,sub_zero] at hr
    have := hu r (by linarith) hB
    have : 0 ≤ η/(1-q) := div_nonneg hη0 h1q.le
    simp only [pow_zero,one_mul]; linarith
  | succ m ih =>
    intro r hB hr
    push_cast at hr
    have hm : (0:ℝ) ≤ m*T₀ := by positivity
    have hrT : T₀ ≤ r := by linarith
    have hprev := ih (r-T₀) (by linarith) (by linarith)
    have e : q*(η/(1-q))+η=η/(1-q) := by field_simp; ring
    calc E r ≤ q*E (r-T₀)+a r := hstep r hrT hB
      _ ≤ q*(q^m*(A/(1-q))+η/(1-q))+η :=
          add_le_add (mul_le_mul_of_nonneg_left hprev hq0) (hη r (by linarith) hB)
      _ = q^(m+1)*(A/(1-q))+η/(1-q) := by nth_rewrite 2 [← e]; rw [pow_succ]; ring

end SlabHeat3D.FiniteMin
