import SlabHeat3D.M4WeakIter

/-!
# M4: the sum of the iteration of le:gr-weak

growing.tex, proof of le:gr-weak: "Iterating, the `i`-th term has exponent
`2A_i-½∑_{j≤l<i}A_l`, and the sum is at most `exp(C(k+1)^5)`."

The `h`-th term is `νe^{5A_0-3A_h}`. Since `A_h≥A_0(1+h/10)` it is at most
`νe^{2A_0}q^h` with `q=e^{-3A_0/10}≤14/15` for `4A_0≥1`, so the sum is at most
`15νe^{2A_0}`, independently of the number of steps (`weak_iter_geom`).
-/

namespace SlabHeat3D.FiniteMin
open Finset

theorem geom_le_fifteen {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 14/15) (H : ℕ) : ∑ h ∈ range H,q^h ≤ 15 := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [sum_range_succ',pow_zero]
    have e : ∑ h ∈ range H,q^(h+1)=q*∑ h ∈ range H,q^h := by
      rw [mul_sum]; exact sum_congr rfl fun h _ => pow_succ' q h
    rw [e]
    nlinarith

/-- **The iteration of le:gr-weak, summed.** With `A_h=A_0(11/10)^h`, `4A_0≥1`,
and `d_h≤νe^{2A_h}+e^{-A_h/2}d_{h+1}` for `h<H`:
`d_0≤15νe^{2A_0}+e^{5A_0-5A_H}d_H`. -/
theorem weak_iter_geom (d : ℕ → ℝ) {A0 ν : ℝ} (hA0 : 1 ≤ 4*A0) (hν : 0 ≤ ν) (H : ℕ)
    (hd : ∀ h<H,d h ≤ ν*Real.exp (2*(A0*(11/10)^h))+Real.exp (-(A0*(11/10)^h)/2)*d (h+1)) :
    d 0 ≤ 15*(ν*Real.exp (2*A0))+Real.exp (5*A0-5*(A0*(11/10)^H))*d H := by
  have hA : 0 ≤ A0 := by linarith
  have h := unroll d (fun h => ν*Real.exp (2*(A0*(11/10)^h))) (fun h => Real.exp (-(A0*(11/10)^h)/2))
    (fun h => (Real.exp_pos _).le) H hd
  have hprod : ∀ h,∏ l ∈ range h,Real.exp (-(A0*(11/10:ℝ)^l)/2)=Real.exp (5*A0-5*(A0*(11/10)^h)) := by
    intro h
    rw [← Real.exp_sum]; congr 1
    rw [← Finset.sum_div,sum_neg_distrib,geom_partial]; ring
  simp only [hprod] at h
  set q := Real.exp (-(3*A0/10))
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq : q ≤ 14/15 := by
    have e1 : q ≤ Real.exp (-(3/40)) := Real.exp_le_exp.mpr (by linarith)
    have e2 : (1:ℝ)+3/40 ≤ Real.exp (3/40) := by linarith [Real.add_one_le_exp (3/40:ℝ)]
    have e3 : Real.exp (-(3/40))*Real.exp (3/40)=1 := by rw [← Real.exp_add]; simp
    have e4 := Real.exp_pos (-(3/40:ℝ))
    nlinarith
  have hterm : ∀ h ∈ range H,Real.exp (5*A0-5*(A0*(11/10)^h))*(ν*Real.exp (2*(A0*(11/10)^h))) ≤
      ν*Real.exp (2*A0)*q^h := by
    intro h _
    have b : 1+(h:ℝ)*(1/10) ≤ (1+1/10:ℝ)^h := one_add_mul_le_pow (by norm_num) h
    have g : A0*(1+(h:ℝ)/10) ≤ A0*(11/10:ℝ)^h := by
      have : (1+1/10:ℝ)=11/10 := by norm_num
      rw [this] at b
      exact mul_le_mul_of_nonneg_left (by linarith) hA
    have eq : Real.exp (2*A0)*q^h=Real.exp (2*A0-(3*A0/10)*h) := by
      rw [← Real.exp_nat_mul,← Real.exp_add]; ring_nf
    rw [mul_assoc,eq,mul_left_comm,← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hν
  have hs := sum_le_sum hterm
  rw [← mul_sum] at hs
  have hg := geom_le_fifteen hq0 hq H
  have hpos : 0 ≤ ν*Real.exp (2*A0) := mul_nonneg hν (Real.exp_pos _).le
  have : ν*Real.exp (2*A0)*∑ h ∈ range H,q^h ≤ ν*Real.exp (2*A0)*15 := mul_le_mul_of_nonneg_left hg hpos
  linarith

end SlabHeat3D.FiniteMin
