import SlabHeat3D.M4Asymp
import SlabHeat3D.M4Concrete

/-!
# M4: degree constants `e^{C d_*^4}` are coarse factors

growing.tex, proof of le:gr-coarse: "The Gram constants `e^{C(j+3)^4}` of Lemma le:budget,
permutations and fixed derivatives are within the budget since `d_*=O(k)`". Here
`d_*/2=mStar n+1=⌈10k+1000log(2+log n)⌉`. With `x=log n`, `mStar n+1≤10x^{1/11}+1000log(2+x)+1
≤A x^{1/8}` (`mStar_le`, `deg_le_rpow`), so `C(mStar n+1)^4≤CA^4x^{1/2}≤c x` eventually for every
`c>0`, and `e^{C(mStar n+1)^4}≤n^c` (`coarse_mStar_exp`). The factorials of the degree are
covered by the same bound (`coarse_mStar_fact`).
-/

namespace SlabHeat3D
open Filter Topology

noncomputable section

theorem one_le_log_three : (1:ℝ) ≤ Real.log 3 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have := Real.exp_one_lt_d9; linarith

/-- `mStar n+1≤10(log n)^{1/11}+1000log(2+log n)+1`. -/
theorem mStar_le (n : ℕ) (hL : 1 ≤ Real.log n) :
    (mStar n:ℝ)+1 ≤ 10*Real.log n^((1:ℝ)/11)+1000*Real.log (2+Real.log n)+1 := by
  set y := 10*(cutDegree n:ℝ)+1000*Real.log (2+Real.log n)
  have hk : (cutDegree n:ℝ) ≤ Real.log n^((1:ℝ)/11) := by
    have h1 := cutDegree_le n hL
    have h3 : 1 ≤ Real.log (2+Real.log n) :=
      one_le_log_three.trans (Real.log_le_log (by norm_num) (by linarith))
    have h4 : 0 ≤ Real.log n^((1:ℝ)/11) := Real.rpow_nonneg (by linarith) _
    exact h1.trans (div_le_self h4 h3)
  have hy : 1 ≤ ⌈y⌉₊ := by
    have : (0:ℝ) < y := by
      have : (0:ℝ) ≤ cutDegree n := Nat.cast_nonneg _
      have : 0 < Real.log (2+Real.log n) := Real.log_pos (by linarith)
      positivity
    exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have e : (mStar n:ℝ)+1=⌈y⌉₊ := by
    unfold mStar; rw [Nat.cast_sub hy]; push_cast; ring
  rw [e]
  have := Nat.ceil_lt_add_one (show 0 ≤ y by
    have : (0:ℝ) ≤ cutDegree n := Nat.cast_nonneg _
    have : 0 ≤ Real.log (2+Real.log n) := Real.log_nonneg (by linarith)
    positivity)
  have : y ≤ 10*Real.log n^((1:ℝ)/11)+1000*Real.log (2+Real.log n) := by
    simp only [y]; linarith
  linarith

/-- For `x≥1`, `10x^{1/11}+1000log(2+x)+1≤16011x^{1/8}`. -/
theorem deg_le_rpow {x : ℝ} (hx : 1 ≤ x) :
    10*x^((1:ℝ)/11)+1000*Real.log (2+x)+1 ≤ 16011*x^((1:ℝ)/8) := by
  have x0 : 0 ≤ x := by linarith
  have a1 : x^((1:ℝ)/11) ≤ x^((1:ℝ)/8) := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have a2 : 1 ≤ x^((1:ℝ)/8) := Real.one_le_rpow hx (by norm_num)
  have l1 : Real.log (2+x) ≤ (2+x)^((1:ℝ)/8)/(1/8) := Real.log_le_rpow_div (by linarith) (by norm_num)
  have l2 : (2+x)^((1:ℝ)/8) ≤ (3*x)^((1:ℝ)/8) := Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
  have l3 : (3*x)^((1:ℝ)/8)=(3:ℝ)^((1:ℝ)/8)*x^((1:ℝ)/8) := Real.mul_rpow (by norm_num) x0
  have l4 : (3:ℝ)^((1:ℝ)/8) ≤ 2 := by
    rw [show (2:ℝ)=(2^(8:ℝ))^((1:ℝ)/8) by rw [← Real.rpow_mul (by norm_num)]; norm_num]
    exact Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
  have l5 : Real.log (2+x) ≤ 16*x^((1:ℝ)/8) := by
    have : (2+x)^((1:ℝ)/8)/(1/8)=8*(2+x)^((1:ℝ)/8) := by ring
    rw [this] at l1
    have : (3:ℝ)^((1:ℝ)/8)*x^((1:ℝ)/8) ≤ 2*x^((1:ℝ)/8) :=
      mul_le_mul_of_nonneg_right l4 (by linarith)
    linarith
  linarith

variable (nS : ℕ → ℕ)

/-- **`e^{C(mStar n+1)^4}` is a coarse factor.** -/
theorem coarse_mStar_exp (hn : Tendsto nS atTop atTop) {C : ℝ} (hC : 0 ≤ C) :
    Coarse nS (fun k => Real.exp (C*((mStar (nS k):ℝ)+1)^4)) := by
  intro c hc
  set A := 16011^4*C
  have hlog : Tendsto (fun k => Real.log (nS k)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)
  have hsq : Tendsto (fun k => Real.log (nS k)^((1:ℝ)/2)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp hlog
  filter_upwards [hlog.eventually (eventually_ge_atTop 1),hsq.eventually (eventually_ge_atTop (A/c))]
    with k h1 h2
  have hn0 : (0:ℝ) < nS k := by
    by_contra h; push Not at h
    have : (nS k:ℝ)=0 := le_antisymm h (Nat.cast_nonneg _)
    rw [this,Real.log_zero] at h1; linarith
  set x := Real.log (nS k)
  have x0 : 0 ≤ x := by linarith
  have m0 : 0 ≤ (mStar (nS k):ℝ)+1 := by positivity
  have b1 := (mStar_le (nS k) h1).trans (deg_le_rpow h1)
  have b2 : ((mStar (nS k):ℝ)+1)^4 ≤ 16011^4*x^((1:ℝ)/2) := by
    have := pow_le_pow_left₀ m0 b1 4
    have e : (16011*x^((1:ℝ)/8))^4=16011^4*x^((1:ℝ)/2) := by
      rw [mul_pow,← Real.rpow_natCast (x^((1:ℝ)/8)),← Real.rpow_mul x0]; norm_num
    linarith
  have b3 : C*((mStar (nS k):ℝ)+1)^4 ≤ c*x := by
    have hs : x^((1:ℝ)/2)*x^((1:ℝ)/2)=x := by
      rw [← Real.rpow_add' x0 (by norm_num)]; norm_num
    have hx2 : 0 ≤ x^((1:ℝ)/2) := Real.rpow_nonneg x0 _
    have : A ≤ c*x^((1:ℝ)/2) := by rwa [div_le_iff₀ hc,mul_comm] at h2
    calc C*((mStar (nS k):ℝ)+1)^4 ≤ C*(16011^4*x^((1:ℝ)/2)) := mul_le_mul_of_nonneg_left b2 hC
      _ = A*x^((1:ℝ)/2) := by simp only [A]; ring
      _ ≤ (c*x^((1:ℝ)/2))*x^((1:ℝ)/2) := mul_le_mul_of_nonneg_right this hx2
      _ = c*x := by rw [mul_assoc,hs]
  rw [abs_of_pos (Real.exp_pos _),Real.rpow_def_of_pos hn0]
  exact Real.exp_le_exp.2 (by linarith [mul_comm c x])

theorem fact_le_exp_sq (d : ℕ) : (d.factorial:ℝ) ≤ Real.exp ((d:ℝ)^2) := by
  have h1 : (d.factorial:ℝ) ≤ (d:ℝ)^d := by exact_mod_cast Nat.factorial_le_pow d
  have h2 : (d:ℝ) ≤ Real.exp d := by linarith [Real.add_one_le_exp (d:ℝ)]
  have h3 : (d:ℝ)^d ≤ Real.exp d^d := pow_le_pow_left₀ (Nat.cast_nonneg _) h2 d
  rw [← Real.exp_nat_mul] at h3
  exact h1.trans (h3.trans (le_of_eq (by rw [sq])))

/-- **Factorials of the degree are coarse**: `(2(mStar n+1)+c)!`. -/
theorem coarse_mStar_fact (hn : Tendsto nS atTop atTop) (c : ℕ) :
    Coarse nS (fun k => (((2*(mStar (nS k)+1)+c).factorial:ℕ):ℝ)) := by
  refine (coarse_mStar_exp nS hn (C:=((c:ℝ)+2)^2) (by positivity)).mono (Eventually.of_forall fun k => ?_)
  set m := (mStar (nS k):ℝ)
  have m0 : 0 ≤ m := Nat.cast_nonneg _
  rw [abs_of_nonneg (by positivity),abs_of_pos (Real.exp_pos _)]
  refine (fact_le_exp_sq _).trans (Real.exp_le_exp.2 ?_)
  have e : (((2*(mStar (nS k)+1)+c:ℕ)):ℝ)=2*(m+1)+c := by push_cast; ring
  rw [e]
  have a1 : 2*(m+1)+c ≤ ((c:ℝ)+2)*(m+1) := by nlinarith [(Nat.cast_nonneg c : (0:ℝ) ≤ c)]
  have a2 : (m+1)^2 ≤ (m+1)^4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have a3 : (2*(m+1)+c)^2 ≤ (((c:ℝ)+2)*(m+1))^2 := pow_le_pow_left₀ (by positivity) a1 2
  calc (2*(m+1)+c)^2 ≤ (((c:ℝ)+2)*(m+1))^2 := a3
    _ = ((c:ℝ)+2)^2*(m+1)^2 := by ring
    _ ≤ ((c:ℝ)+2)^2*(m+1)^4 := mul_le_mul_of_nonneg_left a2 (by positivity)

end
end SlabHeat3D
