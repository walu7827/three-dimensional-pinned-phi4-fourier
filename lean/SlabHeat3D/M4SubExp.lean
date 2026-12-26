import SlabHeat3D.M4ExpSmall
import SlabHeat3D.M4TestParams

/-!
# M4: factors `e^{o(k)}`

pr:dir-energy: "all factors are bounded, `m=k+O(\log k)`", so the damping read-back carries only
factors `e^{o(k)}` next to the decay `e^{-c_2 j_k}` of the start `L_k`. `SubExp f`: `|f|\le e^{δk}`
eventually for every `δ>0`. It is closed under products, contains constants, `C(1+k)`,
`e^{a\sqrt{1+k}+b}` and `K^{h}` for `h\le A\log(1+k)+A'` (`subExp_pow_log`), and an `ExpSmall`
error times a `SubExp` factor is `ExpSmall` (`ExpSmall.mul_subExp`).
-/

namespace SlabHeat3D
open Filter Topology

variable (nS : ℕ → ℕ)

/-- `|f|\le e^{δk}` eventually, for every `δ>0`. -/
def SubExp (f : ℕ → ℝ) : Prop := ∀ δ : ℝ,0<δ → ∀ᶠ k in atTop,|f k| ≤ Real.exp (δ*cutDegree (nS k))

variable {nS}

theorem SubExp.mono {f g : ℕ → ℝ} (hg : SubExp nS g) (h : ∀ᶠ k in atTop,|f k| ≤ |g k|) : SubExp nS f :=
  fun δ hδ => by filter_upwards [hg δ hδ,h] with k h1 h2; exact h2.trans h1

theorem SubExp.mul {f g : ℕ → ℝ} (hf : SubExp nS f) (hg : SubExp nS g) : SubExp nS (fun k => f k*g k) := by
  intro δ hδ
  filter_upwards [hf (δ/2) (by linarith),hg (δ/2) (by linarith)] with k h1 h2
  rw [abs_mul]
  calc |f k| * |g k| ≤ Real.exp (δ/2*cutDegree (nS k))*Real.exp (δ/2*cutDegree (nS k)) :=
        mul_le_mul h1 h2 (abs_nonneg _) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; ring_nf

/-- `a\sqrt{1+k}+b\le δk` eventually. -/
theorem sqrt_lin_ev (hn : Tendsto nS atTop atTop) {a b δ : ℝ} (ha : 0 ≤ a) (hδ : 0<δ) :
    ∀ᶠ k in atTop,a*Real.sqrt (1+cutDegree (nS k))+b ≤ δ*cutDegree (nS k) := by
  set A := (δ/4+a^2/δ+|b|)*(4/(3*δ)) with hAd
  filter_upwards [(cutDegree_seq hn).eventually (eventually_ge_atTop A)] with k hK
  set K := (cutDegree (nS k):ℝ)
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  set s := Real.sqrt (1+K)
  have hs : s^2=1+K := Real.sq_sqrt (by linarith)
  have hab : a*s ≤ δ/4*s^2+a^2/δ := by
    have h0 : 0 ≤ (δ*s-2*a)^2/(4*δ) := by positivity
    have e : (δ*s-2*a)^2/(4*δ)=δ/4*s^2+a^2/δ-a*s := by field_simp; ring
    linarith
  have hb : b ≤ |b| := le_abs_self b
  have hK' : (δ/4+a^2/δ+|b|) ≤ 3*δ/4*K := by
    have := mul_le_mul_of_nonneg_left hK (by positivity : (0:ℝ) ≤ 3*δ/4)
    have e : 3*δ/4*A=δ/4+a^2/δ+|b| := by rw [hAd]; field_simp
    linarith
  rw [hs] at hab
  nlinarith

theorem subExp_exp_sqrt (hn : Tendsto nS atTop atTop) {g : ℕ → ℝ} {a b : ℝ} (ha : 0 ≤ a)
    (hg : ∀ᶠ k in atTop,|g k| ≤ Real.exp (a*Real.sqrt (1+cutDegree (nS k))+b)) : SubExp nS g := by
  intro δ hδ
  filter_upwards [hg,sqrt_lin_ev hn (b:=b) ha hδ] with k h1 h2
  exact h1.trans (Real.exp_le_exp.2 h2)

theorem SubExp.const (hn : Tendsto nS atTop atTop) (c : ℝ) : SubExp nS (fun _ => c) :=
  subExp_exp_sqrt hn (a:=0) (b:=|c|) le_rfl (Eventually.of_forall fun k => by
    rw [zero_mul,zero_add]; exact (le_of_lt (lt_add_one _)).trans (Real.add_one_le_exp _))

/-- `\log y\le2\sqrt y`. -/
theorem log_le_two_sqrt {y : ℝ} (hy : 0<y) : Real.log y ≤ 2*Real.sqrt y := by
  have hs := Real.sqrt_pos.2 hy
  have e : Real.log (Real.sqrt y)=Real.log y/2 := Real.log_sqrt hy.le
  have := Real.log_le_sub_one_of_pos hs
  linarith

theorem subExp_lin (hn : Tendsto nS atTop atTop) {g : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hg : ∀ᶠ k in atTop,|g k| ≤ C*(1+cutDegree (nS k))) : SubExp nS g := by
  refine subExp_exp_sqrt hn (a:=2) (b:=Real.log (C+1)) (by norm_num) ?_
  filter_upwards [hg] with k h
  have hk : (0:ℝ) < 1+cutDegree (nS k) := by have := Nat.cast_nonneg (α:=ℝ) (cutDegree (nS k)); linarith
  refine h.trans ?_
  rw [Real.exp_add,Real.exp_log (by linarith)]
  have h1 : 1+(cutDegree (nS k):ℝ) ≤ Real.exp (2*Real.sqrt (1+cutDegree (nS k))) := by
    have := Real.exp_le_exp.2 (log_le_two_sqrt hk); rwa [Real.exp_log hk] at this
  have := Real.exp_pos (2*Real.sqrt (1+cutDegree (nS k)))
  nlinarith

theorem subExp_pow_log (hn : Tendsto nS atTop atTop) {g : ℕ → ℝ} {K A A' : ℝ} (hK : 1 ≤ K) (hA : 0 ≤ A)
    (hS : ℕ → ℕ) (hh : ∀ᶠ k in atTop,(hS k:ℝ) ≤ A*Real.log (1+cutDegree (nS k))+A')
    (hg : ∀ᶠ k in atTop,|g k| ≤ K^(hS k)) : SubExp nS g := by
  have hL : 0 ≤ Real.log K := Real.log_nonneg hK
  refine subExp_exp_sqrt hn (a:=Real.log K*(2*A)) (b:=Real.log K*A') (by positivity) ?_
  filter_upwards [hg,hh] with k h1 h2
  have hk : (0:ℝ) < 1+cutDegree (nS k) := by have := Nat.cast_nonneg (α:=ℝ) (cutDegree (nS k)); linarith
  refine h1.trans ?_
  rw [show K^(hS k)=Real.exp ((hS k:ℝ)*Real.log K) by rw [Real.exp_nat_mul,Real.exp_log (by linarith)]]
  refine Real.exp_le_exp.2 ?_
  have h3 := log_le_two_sqrt hk
  nlinarith [mul_le_mul_of_nonneg_right h2 hL,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hA) hL]

/-- **An `ExpSmall` error times an `e^{o(k)}` factor is `ExpSmall`.** -/
theorem ExpSmall.mul_subExp {f g : ℕ → ℝ} (hf : ExpSmall nS f) (hg : SubExp nS g) :
    ExpSmall nS (fun k => g k*f k) := by
  obtain ⟨b,hb,h1⟩ := hf
  refine ⟨b/2,by linarith,?_⟩
  filter_upwards [h1,hg (b/2) (by linarith)] with k h1 h2
  rw [abs_mul]
  unfold cutError at h1 ⊢
  calc |g k| * |f k| ≤ Real.exp (b/2*cutDegree (nS k))*Real.exp (-(b*cutDegree (nS k))) :=
        mul_le_mul h2 h1 (abs_nonneg _) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; ring_nf

end SlabHeat3D
