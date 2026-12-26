import SlabHeat3D.M4TestScales
import SlabHeat3D.M4ExpSmall

/-!
# M4: errors smaller than every `e^{-Ck^8}`

pr:dir-energy, end of the proof: the additive errors of the penalty chain "are iterated separately;
all factors are bounded, `m=k+O(\log k)` and `s_m\le e^{Ck^8}`, so they stay in `η_*`". The iteration
multiplies them by at most `e^{C(k^8+1)}`. So the errors must be `K8Small`: below
`e^{-C(k^8+1)}` eventually, for every `C`. Negative powers of size are (`Negl.k8Small`, since
`k^8=o(\log n)`), and so is the last insertion `2^{-P_*}` times the coarse growth (`P_*/k^8\to\infty`).
-/

namespace SlabHeat3D
open Filter Topology

variable (nS : ℕ → ℕ)

/-- `f` is below `e^{-C(k^8+1)}` eventually, for every `C\ge0`. -/
def K8Small (f : ℕ → ℝ) : Prop :=
  ∀ C : ℝ,0 ≤ C → ∀ᶠ k in atTop,|f k| ≤ Real.exp (-(C*((cutDegree (nS k):ℝ)^8+1)))

variable {nS}

theorem K8Small.mono {f g : ℕ → ℝ} (hg : K8Small nS g) (h : ∀ᶠ k in atTop,|f k| ≤ |g k|) : K8Small nS f :=
  fun C hC => by filter_upwards [hg C hC,h] with k h1 h2; exact h2.trans h1

theorem K8Small.add {f g : ℕ → ℝ} (hf : K8Small nS f) (hg : K8Small nS g) : K8Small nS (fun k => f k+g k) := by
  intro C hC
  filter_upwards [hf (C+1) (by linarith),hg (C+1) (by linarith)] with k h1 h2
  set x := (cutDegree (nS k):ℝ)^8+1
  have hx : 1 ≤ x := by have := pow_nonneg (Nat.cast_nonneg (α:=ℝ) (cutDegree (nS k))) 8; simp only [x]; linarith
  have e : Real.exp (-((C+1)*x))=Real.exp (-(C*x))*Real.exp (-x) := by rw [← Real.exp_add]; ring_nf
  have hl : Real.exp (-x) ≤ 1/2 := by
    have := Real.add_one_le_exp x
    rw [Real.exp_neg]; rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
  have h0 := Real.exp_pos (-(C*x))
  rw [e] at h1 h2
  calc |f k+g k| ≤ |f k|+|g k| := abs_add_le _ _
    _ ≤ Real.exp (-(C*x))*Real.exp (-x)+Real.exp (-(C*x))*Real.exp (-x) := add_le_add h1 h2
    _ ≤ _ := by nlinarith

/-- Multiplying by a factor at most `e^{C_0(k^8+1)}`. -/
theorem K8Small.mul_exp {f g : ℕ → ℝ} (hf : K8Small nS f) {C0 : ℝ} (hC0 : 0 ≤ C0)
    (hg : ∀ᶠ k in atTop,|g k| ≤ Real.exp (C0*((cutDegree (nS k):ℝ)^8+1))) : K8Small nS (fun k => g k*f k) := by
  intro C hC
  filter_upwards [hf (C+C0) (by linarith),hg] with k h1 h2
  set x := (cutDegree (nS k):ℝ)^8+1
  rw [abs_mul]
  calc |g k| * |f k| ≤ Real.exp (C0*x)*Real.exp (-((C+C0)*x)) :=
        mul_le_mul h2 h1 (abs_nonneg _) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; ring_nf

theorem K8Small.const_mul {f : ℕ → ℝ} (hf : K8Small nS f) (a : ℝ) : K8Small nS (fun k => a*f k) :=
  hf.mul_exp (C0:=|a|) (abs_nonneg _) (Eventually.of_forall fun k => by
    have hx : 1 ≤ (cutDegree (nS k):ℝ)^8+1 := by
      have := pow_nonneg (Nat.cast_nonneg (α:=ℝ) (cutDegree (nS k))) 8; linarith
    have h1 := Real.add_one_le_exp (|a| * ((cutDegree (nS k):ℝ)^8+1))
    have h2 : |a| ≤ |a| * ((cutDegree (nS k):ℝ)^8+1) := le_mul_of_one_le_right (abs_nonneg a) hx
    linarith)

theorem K8Small.sqrt {f : ℕ → ℝ} (hf : K8Small nS f) : K8Small nS (fun k => Real.sqrt |f k|) := by
  intro C hC
  filter_upwards [hf (2*C) (by linarith)] with k h1
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  have e : Real.exp (-(C*((cutDegree (nS k):ℝ)^8+1)))=Real.sqrt (Real.exp (-(2*C*((cutDegree (nS k):ℝ)^8+1)))) := by
    symm
    rw [Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le,← Real.exp_add]; ring_nf
  rw [e]; exact Real.sqrt_le_sqrt h1

/-- **Negative powers of size are `K8Small`.** -/
theorem Negl.k8Small (hn : Tendsto nS atTop atTop) {f : ℕ → ℝ} (hf : Negl nS f) : K8Small nS f := by
  obtain ⟨c,hc,h⟩ := hf
  intro C hC
  have hco := coarse_exp hn (C:=2*C) (by linarith) c hc
  filter_upwards [h,hco,(cutDegree_seq hn).eventually (eventually_ge_atTop 1),npos_eventually hn] with k hk hk2 hk1 hn1
  set K := (cutDegree (nS k):ℝ)
  have hu := cutU_ge_one hk1
  rw [abs_of_pos (Real.exp_pos _)] at hk2
  have hK8 : K^8+1 ≤ 2*(K^11*cutU (nS k)^3) := by
    have h1 : K^8 ≤ K^11 := pow_le_pow_right₀ hk1 (by norm_num)
    have h2 : 1 ≤ K^11 := one_le_pow₀ hk1
    have h3 : 1 ≤ cutU (nS k)^3 := one_le_pow₀ hu
    nlinarith
  have hE : Real.exp (C*(K^8+1)) ≤ (nS k:ℝ)^c :=
    (Real.exp_le_exp.2 (by nlinarith)).trans hk2
  have hn0 : (0:ℝ) < (nS k:ℝ)^c := Real.rpow_pos_of_pos (by linarith) _
  refine hk.trans ?_
  rw [Real.rpow_neg (by linarith),Real.exp_neg]
  exact inv_anti₀ (Real.exp_pos _) hE

/-- `K8Small` errors are `ExpSmall`. -/
theorem K8Small.expSmall {f : ℕ → ℝ} (hf : K8Small nS f) : ExpSmall nS f := by
  refine ⟨1,one_pos,?_⟩
  filter_upwards [hf 1 zero_le_one] with k hk
  refine hk.trans ?_
  unfold cutError
  refine Real.exp_le_exp.2 ?_
  set K := (cutDegree (nS k):ℝ)
  have hK : 0 ≤ K := Nat.cast_nonneg _
  rcases le_or_gt K 1 with h|h
  · nlinarith [pow_nonneg hK 8]
  · have : K ≤ K^8 := by
      calc K = K^1 := (pow_one K).symm
        _ ≤ K^8 := pow_le_pow_right₀ h.le (by norm_num)
    linarith

end SlabHeat3D
