import SlabHeat3D.M4AsympDeg

/-!
# M4: the degree `m_*` is linear in `k`

`k=\lfloor(\log n)^{1/11}/\log(2+\log n)\rfloor` and `m_*+1=\lceil10k+1000\log(2+\log n)\rceil`.
Since `\log(2+L)^2\le C L^{1/11}` (`Real.log_le_rpow_div`) and `L^{1/11}<(k+1)\log(2+L)`,
`\log(2+\log n)\le C(k+1)` (`loglog_le_cut`), hence `m_*+1\le C(1+k)` (`mStar_lin`). So a
factor `e^{c(m_*+1)}` from the plain norm of the test (`norm_le_lamI`) is `e^{O(ck)}`.
-/

namespace SlabHeat3D
noncomputable section

theorem loglog_le_cut (n : ℕ) (hL : 1 ≤ Real.log n) :
    Real.log (2+Real.log n) ≤ 1000*((cutDegree n:ℝ)+1) := by
  set L := Real.log n with hLd
  have hL0 : 0 ≤ L := by linarith
  set ℓ := Real.log (2+L) with hℓd
  have hℓ0 : 0 < ℓ := Real.log_pos (by linarith)
  -- `L^{1/11}<(k+1)ℓ`
  have h1 : L^((1:ℝ)/11)/ℓ < (cutDegree n:ℝ)+1 := by
    unfold cutDegree; rw [← hLd,← hℓd]; exact Nat.lt_floor_add_one _
  have h1' : L^((1:ℝ)/11) < ((cutDegree n:ℝ)+1)*ℓ := by rwa [div_lt_iff₀ hℓ0] at h1
  -- `ℓ\le22(2+L)^{1/22}`
  have h2 : ℓ ≤ (2+L)^((1:ℝ)/22)/(1/22) := Real.log_le_rpow_div (by linarith) (by norm_num)
  have h2' : ℓ^2 ≤ 484*(2+L)^((1:ℝ)/11) := by
    have hp : 0 ≤ (2+L)^((1:ℝ)/22) := Real.rpow_nonneg (by linarith) _
    have hsq : ((2+L)^((1:ℝ)/22))^2=(2+L)^((1:ℝ)/11) := by
      rw [← Real.rpow_natCast,← Real.rpow_mul (by linarith)]; norm_num
    calc ℓ^2 ≤ ((2+L)^((1:ℝ)/22)/(1/22))^2 := pow_le_pow_left₀ hℓ0.le h2 2
      _ = 484*(2+L)^((1:ℝ)/11) := by rw [div_pow,hsq]; ring
  -- `(2+L)^{1/11}\le3^{1/11}L^{1/11}\le2L^{1/11}`
  have h3 : (2+L)^((1:ℝ)/11) ≤ 2*L^((1:ℝ)/11) := by
    have : 2+L ≤ 3*L := by linarith
    calc (2+L)^((1:ℝ)/11) ≤ (3*L)^((1:ℝ)/11) := Real.rpow_le_rpow (by linarith) this (by norm_num)
      _ = 3^((1:ℝ)/11)*L^((1:ℝ)/11) := Real.mul_rpow (by norm_num) hL0
      _ ≤ 2*L^((1:ℝ)/11) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hL0 _)
          have e : ((2:ℝ)^(11:ℕ))^((1:ℝ)/11)=2 := by
            rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num)]; norm_num
          calc (3:ℝ)^((1:ℝ)/11) ≤ ((2:ℝ)^(11:ℕ))^((1:ℝ)/11) := Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
            _ = 2 := e
  -- `ℓ^2<968(k+1)ℓ`
  have h4 : ℓ^2 < 968*(((cutDegree n:ℝ)+1)*ℓ) := by
    calc ℓ^2 ≤ 484*(2*L^((1:ℝ)/11)) := h2'.trans (by linarith)
      _ < 968*(((cutDegree n:ℝ)+1)*ℓ) := by linarith
  have h5 : ℓ < 968*((cutDegree n:ℝ)+1) := by
    by_contra hc; push Not at hc
    have := mul_le_mul_of_nonneg_right hc hℓ0.le
    nlinarith
  linarith [Nat.cast_nonneg (α:=ℝ) (cutDegree n)]

/-- **`m_*` is linear in `k`.** -/
theorem mStar_lin (n : ℕ) (hL : 1 ≤ Real.log n) : (mStar n:ℝ)+1 ≤ 1000011*(1+(cutDegree n:ℝ)) := by
  have h0 : 0 ≤ Real.log n := by linarith
  have hk : (0:ℝ) ≤ cutDegree n := Nat.cast_nonneg _
  have hy : 0 ≤ 10*(cutDegree n:ℝ)+1000*Real.log (2+Real.log n) := by
    have := Real.log_nonneg (by linarith : (1:ℝ) ≤ 2+Real.log n); positivity
  have h1 : (mStar n:ℝ) ≤ 10*(cutDegree n:ℝ)+1000*Real.log (2+Real.log n)+1 := by
    unfold mStar
    have := Nat.ceil_lt_add_one hy
    have h2 : ((⌈10*(cutDegree n:ℝ)+1000*Real.log (2+Real.log n)⌉₊-1:ℕ):ℝ) ≤
        (⌈10*(cutDegree n:ℝ)+1000*Real.log (2+Real.log n)⌉₊:ℝ) := by exact_mod_cast Nat.sub_le _ _
    linarith
  have h2 := loglog_le_cut n hL
  nlinarith

end
end SlabHeat3D
