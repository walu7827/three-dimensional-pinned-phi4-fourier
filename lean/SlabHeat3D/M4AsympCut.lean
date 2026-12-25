import SlabHeat3D.M4AsympDeg

/-!
# M4: the expansion cost of technical.tex is coarse

technical.tex bounds the logarithm of the expansion cost by `C'k^{11}u_*^3=o(\log n)`, with
`k=⌊(\log n)^{1/11}/\log(2+\log n)⌋` (`cutDegree`). Here: `\exp(C(k+1)^{11})` is coarse
(`coarse_cut11`), since `k^{11}\le\log n/\log(2+\log n)^{11}`. It covers the factors growing with the
total number of insertions `P_*=⌈k^8u_*^2⌉\le(k+1)^{11}` and with `\log s_m\le Ck^8`.
-/

namespace SlabHeat3D
open Filter Topology

variable {nS : ℕ → ℕ}

theorem cut_pow11_le (n : ℕ) (hL : 0 ≤ Real.log n) :
    (cutDegree n:ℝ)^11 ≤ Real.log n/Real.log (2+Real.log n)^11 := by
  have hl : 0 < Real.log (2+Real.log n) := Real.log_pos (by linarith)
  have h0 : 0 ≤ Real.log n^((1:ℝ)/11)/Real.log (2+Real.log n) := by positivity
  have hk : (cutDegree n:ℝ) ≤ Real.log n^((1:ℝ)/11)/Real.log (2+Real.log n) := Nat.floor_le h0
  have := pow_le_pow_left₀ (Nat.cast_nonneg _) hk 11
  have e : (Real.log n^((1:ℝ)/11)/Real.log (2+Real.log n))^11=Real.log n/Real.log (2+Real.log n)^11 := by
    rw [div_pow,← Real.rpow_natCast (Real.log n^((1:ℝ)/11)),← Real.rpow_mul hL]; norm_num
  linarith

/-- **`\exp(C(k+1)^{11})` is coarse.** -/
theorem coarse_cut11 (hn : Tendsto nS atTop atTop) {C : ℝ} (hC : 0 ≤ C) :
    Coarse nS (fun j => Real.exp (C*((cutDegree (nS j):ℝ)+1)^11)) := by
  intro c hc
  have hlog : Tendsto (fun k => Real.log (nS k)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)
  have hll : Tendsto (fun k => Real.log (2+Real.log (nS k))^11) atTop atTop :=
    (tendsto_pow_atTop (by norm_num)).comp
      (Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ 2 hlog))
  filter_upwards [hlog.eventually (eventually_ge_atTop (2*(2^11*C)/c+1)),
    hll.eventually (eventually_ge_atTop (2*(2^11*C)/c+1))] with k h1 h2
  have hn0 : (0:ℝ) < nS k := by
    by_contra h; push Not at h
    have : (nS k:ℝ)=0 := le_antisymm h (Nat.cast_nonneg _)
    rw [this,Real.log_zero] at h1; have : 0 ≤ 2*(2^11*C)/c := by positivity
    linarith
  set L := Real.log (nS k)
  have hA : 0 ≤ 2*(2^11*C)/c := by positivity
  have L0 : 0 ≤ L := by linarith
  set q := Real.log (2+L)^11
  have q0 : 0 < q := by linarith
  set x := (cutDegree (nS k):ℝ)
  have x0 : 0 ≤ x := Nat.cast_nonneg _
  have hx : x^11 ≤ L/q := cut_pow11_le (nS k) L0
  -- `(x+1)^{11}\le 2^{11}(1+x^{11})`
  have hb : (x+1)^11 ≤ 2^11*(1+x^11) := by
    rcases le_total x 1 with h|h
    · have : (x+1)^11 ≤ 2^11 := pow_le_pow_left₀ (by linarith) (by linarith) 11
      have : 0 ≤ x^11 := by positivity
      nlinarith
    · have : (x+1)^11 ≤ (2*x)^11 := pow_le_pow_left₀ (by linarith) (by linarith) 11
      have e : (2*x)^11=2^11*x^11 := by ring
      nlinarith
  have hcA : c*(2*(2^11*C)/c)=2*(2^11*C) := by field_simp
  have t1 : 2^11*C ≤ c*L/2 := by nlinarith
  have t2 : 2^11*C*(L/q) ≤ c*L/2 := by
    have : 2^11*C ≤ c*q/2 := by nlinarith
    calc 2^11*C*(L/q) ≤ c*q/2*(L/q) := mul_le_mul_of_nonneg_right this (by positivity)
      _ = c*L/2 := by field_simp
  have key : C*(x+1)^11 ≤ c*L := by
    have := mul_le_mul_of_nonneg_left hb hC
    have := mul_le_mul_of_nonneg_left hx (by positivity : (0:ℝ) ≤ 2^11*C)
    nlinarith
  rw [abs_of_pos (Real.exp_pos _),Real.rpow_def_of_pos hn0]
  exact Real.exp_le_exp.2 (by linarith [mul_comm c L])

end SlabHeat3D
