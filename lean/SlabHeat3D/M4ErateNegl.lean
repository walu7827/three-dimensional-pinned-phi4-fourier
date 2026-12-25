import SlabHeat3D.M4GqCoarse

/-!
# M4: the multi-reading near box is coarse and its tail is negligible

The diagonal error `Gq(√count(r_b)T+e^{-rate(2k+6)r_b}X+εX)` of `diagQ_le` needs a box radius
`r_b`. With `r_b=⌈(log n)^2⌉` (`rbStar`): `count194 r_b=4(2r_b+1)^3` is polylogarithmic, hence
coarse (`coarse_sqrt_count`), and since `rate194 ν N=δ_ν/(2(N+2))^2` with `N+2=O(mStar n)=O((log n)^{1/8})`,
the tail `e^{-rate·r_b}≤e^{-c(log n)^{7/4}}≤n^{-1}` eventually (`negl_erate`).
-/

namespace SlabHeat3D.EulerSum
open Finset Filter
noncomputable section

theorem count194_eq (rb : ℕ) : (count194 rb:ℝ) = 4*(2*(rb:ℝ)+1)^3 := by
  unfold count194
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_coe]
  simp only [box192,Finset.card_product,Int.card_Icc,Fintype.card_bool]
  have : ((rb:ℤ)+1-(-(rb:ℤ))).toNat = 2*rb+1 := by omega
  rw [this]; push_cast; ring

variable (nS : ℕ → ℕ)

/-- `(log n)^p` is coarse. -/
theorem coarse_logpow (hn : Tendsto nS atTop atTop) (p : ℕ) :
    Coarse nS (fun j => Real.log (nS j)^p) := by
  rcases Nat.eq_zero_or_pos p with h|hp
  · subst h; simpa using Coarse.const (nS:=nS) hn 1
  intro c hc
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  set e := c/(2*p)
  have he : 0 < e := by positivity
  have hbig : Tendsto (fun j => (nS j:ℝ)^(c/2)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp (tendsto_natCast_atTop_atTop.comp hn)
  filter_upwards [npos_eventually hn,hbig.eventually (eventually_ge_atTop ((1/e)^p))] with j h1 h2
  have x0 : (0:ℝ) ≤ nS j := by linarith
  have l0 : 0 ≤ Real.log (nS j) := Real.log_nonneg h1
  rw [abs_of_nonneg (by positivity)]
  have l1 : Real.log (nS j) ≤ (nS j:ℝ)^e/e := Real.log_le_rpow_div x0 he
  have l2 := pow_le_pow_left₀ l0 l1 p
  have e1 : ((nS j:ℝ)^e/e)^p = (1/e)^p*(nS j:ℝ)^(c/2) := by
    rw [div_eq_mul_one_div,mul_pow,← Real.rpow_natCast ((nS j:ℝ)^e),← Real.rpow_mul x0,mul_comm]
    congr 2; simp only [e]; field_simp
  rw [e1] at l2
  have e2 : (nS j:ℝ)^c = (nS j:ℝ)^(c/2)*(nS j:ℝ)^(c/2) := by
    rw [← Real.rpow_add (by linarith)]; ring_nf
  have h3 : 0 ≤ (nS j:ℝ)^(c/2) := by positivity
  rw [e2]; nlinarith

/-- The near-box radius `r_b=⌈(log n)^2⌉`. -/
def rbStar (n : ℕ) : ℕ := ⌈Real.log n^2⌉₊

theorem rbStar_le (n : ℕ) : (rbStar n:ℝ) ≤ Real.log n^2+1 :=
  (Nat.ceil_lt_add_one (by positivity)).le

theorem coarse_sqrt_count (hn : Tendsto nS atTop atTop) :
    Coarse nS (fun j => Real.sqrt (count194 (rbStar (nS j)))) := by
  have hg : Coarse nS (fun j => 4*(2*(Real.log (nS j)^2+1)+1)^3) :=
    (Coarse.const hn 4).mul hn ((((Coarse.const hn 2).mul hn ((coarse_logpow nS hn 2).add hn
      (Coarse.const hn 1))).add hn (Coarse.const hn 1)).pow hn 3)
  refine hg.mono ?_
  filter_upwards [npos_eventually hn] with j h1
  have l0 : 0 ≤ Real.log (nS j) := Real.log_nonneg h1
  have c1 : (1:ℝ) ≤ count194 (rbStar (nS j)) := one_le_count194 _
  rw [abs_of_nonneg (Real.sqrt_nonneg _),abs_of_nonneg (by positivity)]
  have sq : Real.sqrt (count194 (rbStar (nS j))) ≤ count194 (rbStar (nS j)) :=
    Real.sqrt_le_iff.2 ⟨by linarith,by nlinarith⟩
  refine sq.trans ?_
  rw [count194_eq]
  have r1 := rbStar_le (nS j)
  have r0 : (0:ℝ) ≤ rbStar (nS j) := Nat.cast_nonneg _
  have := pow_le_pow_left₀ (by positivity) (show 2*(rbStar (nS j):ℝ)+1 ≤ 2*(Real.log (nS j)^2+1)+1 by linarith) 3
  linarith

/-- **The near-box tail is smaller than every power of `n`**: for every `c`, eventually `≤n^{-c}`. -/
theorem negl_erate (hn : Tendsto nS atTop atTop) {ν : ℝ} (p : 0<ν) (kS : ℕ → ℕ) {A : ℝ}
    (hk : ∀ᶠ j in atTop,(kS j:ℝ)+4 ≤ A*((mStar (nS j):ℝ)+1)) (c : ℝ) :
    ∀ᶠ j in atTop,erate ν (2*kS j+6) (rbStar (nS j)) ≤ (nS j:ℝ)^(-c) := by
  set δ := slabDecayRate ν 1
  have δp : 0 < δ := slab_decay_pos p (zero_le_one (α:=ℝ))
  set B : ℝ := 16*A^2*16011^2
  have hlog : Tendsto (fun j => Real.log (nS j)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)
  have h34 : Tendsto (fun j => Real.log (nS j)^((3:ℝ)/4)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp hlog
  filter_upwards [hk,hlog.eventually (eventually_ge_atTop 1),h34.eventually (eventually_ge_atTop (c*B/δ))]
    with j hj h1 h2
  set x := Real.log (nS j)
  have x0 : 0 < x := by linarith
  have n0 : (0:ℝ) < nS j := by
    by_contra h; push Not at h
    have : (nS j:ℝ)=0 := le_antisymm h (Nat.cast_nonneg _)
    simp only [x,this,Real.log_zero] at h1; linarith
  set D : ℝ := ((2*(2*kS j+6+2):ℕ):ℝ)
  have hD : D = 4*((kS j:ℝ)+4) := by simp only [D]; push_cast; ring
  have D0 : 0 < D := by rw [hD]; positivity
  have m1 := (mStar_le (nS j) h1).trans (deg_le_rpow h1)
  have m0 : (0:ℝ) ≤ (mStar (nS j):ℝ)+1 := by positivity
  have x8 : 0 ≤ x^((1:ℝ)/8) := Real.rpow_nonneg x0.le _
  have hm2 : ((mStar (nS j):ℝ)+1)^2 ≤ 16011^2*x^((1:ℝ)/4) := by
    have := pow_le_pow_left₀ m0 m1 2
    have e : (16011*x^((1:ℝ)/8))^2 = 16011^2*x^((1:ℝ)/4) := by
      rw [mul_pow,← Real.rpow_natCast (x^((1:ℝ)/8)),← Real.rpow_mul x0.le]; norm_num
    linarith
  have hD2 : D^2 ≤ B*x^((1:ℝ)/4) := by
    have a : D ≤ 4*(A*((mStar (nS j):ℝ)+1)) := by rw [hD]; linarith
    have b := pow_le_pow_left₀ D0.le a 2
    have e : (4*(A*((mStar (nS j):ℝ)+1)))^2 = 16*A^2*((mStar (nS j):ℝ)+1)^2 := by ring
    rw [e] at b
    have := mul_le_mul_of_nonneg_left hm2 (show 0 ≤ 16*A^2 by positivity)
    simp only [B]; nlinarith
  have x4 : 0 < x^((1:ℝ)/4) := Real.rpow_pos_of_pos x0 _
  have B0 : 0 < B := by
    by_contra h; push Not at h
    have : B*x^((1:ℝ)/4) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h x4.le
    nlinarith [pow_pos D0 2]
  have rb2 : x^2 ≤ (rbStar (nS j):ℝ) := Nat.le_ceil _
  have hrate : δ/(B*x^((1:ℝ)/4)) ≤ rate194 ν (2*kS j+6) := by
    unfold rate194 rankRate
    exact div_le_div_of_nonneg_left δp.le (by positivity) hD2
  have x74 : x^2 = x^((1:ℝ)/4)*(x^((3:ℝ)/4)*x) := by
    rw [← mul_assoc,← Real.rpow_add x0]; norm_num; ring
  have key : c*x ≤ rate194 ν (2*kS j+6)*(rbStar (nS j):ℝ) := by
    have r0 : 0 ≤ δ/(B*x^((1:ℝ)/4)) := by positivity
    have s1 : δ/(B*x^((1:ℝ)/4))*x^2 ≤ rate194 ν (2*kS j+6)*(rbStar (nS j):ℝ) :=
      mul_le_mul hrate rb2 (by positivity) ((rate_pos194 p _).le)
    have s2 : δ/(B*x^((1:ℝ)/4))*x^2 = (δ/B)*x^((3:ℝ)/4)*x := by
      rw [x74]; field_simp
    have s3 : c ≤ (δ/B)*x^((3:ℝ)/4) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ B0]
      have := (div_le_iff₀ δp).1 h2
      linarith
    nlinarith
  unfold erate
  rw [Real.rpow_def_of_pos n0]
  exact Real.exp_le_exp.2 (by nlinarith)

/-- In particular the tail is negligible. -/
theorem negl_erate' (hn : Tendsto nS atTop atTop) {ν : ℝ} (p : 0<ν) (kS : ℕ → ℕ) {A : ℝ}
    (hk : ∀ᶠ j in atTop,(kS j:ℝ)+4 ≤ A*((mStar (nS j):ℝ)+1)) :
    Negl nS (fun j => erate ν (2*kS j+6) (rbStar (nS j))) :=
  ⟨1,one_pos,by
    filter_upwards [negl_erate nS hn p kS hk 1] with j h
    rwa [abs_of_pos (show 0 < erate ν (2*kS j+6) (rbStar (nS j)) from Real.exp_pos _)]⟩

end
end SlabHeat3D.EulerSum
