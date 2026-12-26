import SlabHeat3D.M4ExpSmall

/-!
# M4: factors `e^{C(1+k)^a}`

The factors that may multiply the last insertion `2^{-P_*}` (le:gr-sum: "never multiplied by the
coarse bound") are explicit: `σ^{j}`, `p=jB_d`, `e^{b'B_*}` with `b'=O(j)`, `B_*=k`. `PolyExp a f`:
`|f|\le e^{C(1+k)^a}` eventually. It is closed under products, sums and constants, contains
`e^{g}` for `|g|\le C(1+k)^a`, and grows in `a` (`PolyExp.mul`, `PolyExp.add`, `PolyExp.const`,
`polyExp_exp`, `PolyExp.deg`). With `a\le7` and `P\ge k^8/4`, `f2^{-P}` is `ExpSmall`
(`expSmall_polyExp`).
-/

namespace SlabHeat3D
open Filter Topology

variable (nS : ℕ → ℕ)

/-- `|f|\le e^{C(1+k)^a}` eventually. -/
def PolyExp (a : ℕ) (f : ℕ → ℝ) : Prop :=
  ∃ C : ℝ,0 ≤ C ∧ ∀ᶠ k in atTop,|f k| ≤ Real.exp (C*(1+(cutDegree (nS k):ℝ))^a)

variable {nS}

theorem one_le_kpow (n : ℕ) (a : ℕ) : 1 ≤ (1+(cutDegree n:ℝ))^a :=
  one_le_pow₀ (by have := Nat.cast_nonneg (α:=ℝ) (cutDegree n); linarith)

theorem PolyExp.mono {a : ℕ} {f g : ℕ → ℝ} (hg : PolyExp nS a g) (h : ∀ᶠ k in atTop,|f k| ≤ |g k|) :
    PolyExp nS a f := by
  obtain ⟨C,hC,h1⟩ := hg
  exact ⟨C,hC,by filter_upwards [h1,h] with k h1 h2; exact h2.trans h1⟩

theorem PolyExp.deg {a b : ℕ} (hab : a ≤ b) {f : ℕ → ℝ} (hf : PolyExp nS a f) : PolyExp nS b f := by
  obtain ⟨C,hC,h1⟩ := hf
  refine ⟨C,hC,?_⟩
  filter_upwards [h1] with k h1
  refine h1.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hC))
  exact pow_le_pow_right₀ (by have := Nat.cast_nonneg (α:=ℝ) (cutDegree (nS k)); linarith) hab

theorem PolyExp.const (a : ℕ) (c : ℝ) : PolyExp nS a (fun _ => c) := by
  refine ⟨|c|,abs_nonneg c,Eventually.of_forall fun k => ?_⟩
  have h1 := one_le_kpow (nS k) a
  calc |c| ≤ |c|+1 := by linarith
    _ ≤ Real.exp |c| := Real.add_one_le_exp _
    _ ≤ _ := Real.exp_le_exp.2 (le_mul_of_one_le_right (abs_nonneg c) h1)

theorem PolyExp.mul {a : ℕ} {f g : ℕ → ℝ} (hf : PolyExp nS a f) (hg : PolyExp nS a g) :
    PolyExp nS a (fun k => f k*g k) := by
  obtain ⟨C,hC,h1⟩ := hf
  obtain ⟨D,hD,h2⟩ := hg
  refine ⟨C+D,by linarith,?_⟩
  filter_upwards [h1,h2] with k h1 h2
  rw [abs_mul,add_mul,Real.exp_add]
  exact mul_le_mul h1 h2 (abs_nonneg _) (Real.exp_pos _).le

theorem PolyExp.add {a : ℕ} {f g : ℕ → ℝ} (hf : PolyExp nS a f) (hg : PolyExp nS a g) :
    PolyExp nS a (fun k => f k+g k) := by
  obtain ⟨C,hC,h1⟩ := hf
  obtain ⟨D,hD,h2⟩ := hg
  refine ⟨C+D+1,by linarith,?_⟩
  filter_upwards [h1,h2] with k h1 h2
  set x := (1+(cutDegree (nS k):ℝ))^a
  have hx := one_le_kpow (nS k) a
  have e1 : Real.exp (C*x) ≤ Real.exp ((C+D)*x) := Real.exp_le_exp.2 (by nlinarith)
  have e2 : Real.exp (D*x) ≤ Real.exp ((C+D)*x) := Real.exp_le_exp.2 (by nlinarith)
  have e3 : 2*Real.exp ((C+D)*x) ≤ Real.exp ((C+D+1)*x) := by
    rw [show (C+D+1)*x=(C+D)*x+x by ring,Real.exp_add]
    have : 2 ≤ Real.exp x := by
      have := Real.add_one_le_exp x; linarith
    have := Real.exp_pos ((C+D)*x); nlinarith
  calc |f k+g k| ≤ |f k|+|g k| := abs_add_le _ _
    _ ≤ _ := by linarith

theorem polyExp_exp {a : ℕ} {g : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hg : ∀ᶠ k in atTop,g k ≤ C*(1+(cutDegree (nS k):ℝ))^a) : PolyExp nS a (fun k => Real.exp (g k)) := by
  refine ⟨C,hC,?_⟩
  filter_upwards [hg] with k h
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.2 h

/-- A factor at most `C(1+k)^a` is `PolyExp a`. -/
theorem polyExp_poly {a : ℕ} {f : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ᶠ k in atTop,|f k| ≤ C*(1+(cutDegree (nS k):ℝ))^a) : PolyExp nS a f := by
  refine ⟨C,hC,?_⟩
  filter_upwards [hf] with k h
  exact h.trans ((le_of_lt (lt_add_one _)).trans (Real.add_one_le_exp _))

/-- **`f2^{-P}` is `ExpSmall` for `f` of degree `\le7` and `P\ge k^8/4`.** -/
theorem expSmall_polyExp (hn : Tendsto nS atTop atTop) {a : ℕ} (ha : a ≤ 7) {f : ℕ → ℝ} (hf : PolyExp nS a f)
    (P : ℕ → ℕ) (hP : ∀ᶠ k in atTop,(cutDegree (nS k):ℝ)^8/4 ≤ P k) :
    ExpSmall nS (fun k => f k*(2:ℝ)^(-(P k:ℤ))) := by
  obtain ⟨C,hC,h1⟩ := hf.deg ha
  refine expSmall_pow2 hn hC P hP ?_
  filter_upwards [h1] with k h1
  rw [abs_mul,abs_of_pos (by positivity : (0:ℝ)<(2:ℝ)^(-(P k:ℤ)))]
  exact mul_le_mul_of_nonneg_right h1 (by positivity)

end SlabHeat3D
