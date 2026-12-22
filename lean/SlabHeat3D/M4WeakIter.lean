import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field

/-!
# M4: the iteration at the end of le:gr-weak

Paper, growing.tex, proof of Lemma le:gr-weak:

> Given the starting degree `j`, use at degree `i=j+2h'` the parameters
> `A_i=C_1(k+1)^5(11/10)^{h'}` […] For `C_1` large […]
> `d_i(x)≤n^{-1/2}e^{2A_i}+e^{-A_i/2}d_{i+2}(x)`.
> Iterating, the `i`-th term has exponent `2A_i-½∑_{j≤l<i}A_l`, and the sum
> is at most `exp(C(k+1)^5)`. The final reading is bounded by the norm of the
> last solution, and the product in front of it is at most `n^{-1}` because
> the last `A_i` exceeds `L_n/4.4` while `A_j=o(L_n)`.

`unroll` iterates a linear recursion; `weak_iter` evaluates the exponents
for `A_h=A_0(11/10)^h`: `∑_{l<h}A_l=10(A_h-A_0)`, so the `h`-th term is
`ν e^{5A_0-3A_h}≤νe^{2A_0}` and the final factor is `e^{5A_0-5A_H}`.
-/

namespace SlabHeat3D.FiniteMin
open Finset

/-- Unrolling `d_h≤a_h+q_hd_{h+1}`, `q_h≥0`. -/
theorem unroll (d a q : ℕ → ℝ) (hq : ∀ h,0 ≤ q h) (H : ℕ)
    (hd : ∀ h<H,d h ≤ a h+q h*d (h+1)) :
    d 0 ≤ ∑ h ∈ range H,(∏ l ∈ range h,q l)*a h+(∏ l ∈ range H,q l)*d H := by
  induction H with
  | zero => simp
  | succ H ih =>
    have h1 := ih fun h hh => hd h (by omega)
    have h2 := hd H (by omega)
    have hp : 0 ≤ ∏ l ∈ range H,q l := prod_nonneg fun l _ => hq l
    rw [sum_range_succ,prod_range_succ]
    nlinarith [mul_le_mul_of_nonneg_left h2 hp]

theorem geom_partial (A0 : ℝ) (h : ℕ) :
    ∑ l ∈ range h,A0*(11/10:ℝ)^l=10*(A0*(11/10)^h-A0) := by
  induction h with
  | zero => simp
  | succ h ih => rw [sum_range_succ,ih,pow_succ]; ring

/-- **The iteration of le:gr-weak.** With `A_h=A_0(11/10)^h`, `A_0≥0`, and
`d_h≤νe^{2A_h}+e^{-A_h/2}d_{h+1}` for `h<H`,
`d_0≤Hνe^{2A_0}+e^{5A_0-5A_H}d_H`. -/
theorem weak_iter (d : ℕ → ℝ) {A0 ν : ℝ} (hA0 : 0 ≤ A0) (hν : 0 ≤ ν) (H : ℕ)
    (hd : ∀ h<H,d h ≤ ν*Real.exp (2*(A0*(11/10)^h))+Real.exp (-(A0*(11/10)^h)/2)*d (h+1)) :
    d 0 ≤ H*(ν*Real.exp (2*A0))+Real.exp (5*A0-5*(A0*(11/10)^H))*d H := by
  have h := unroll d (fun h => ν*Real.exp (2*(A0*(11/10)^h))) (fun h => Real.exp (-(A0*(11/10)^h)/2))
    (fun h => (Real.exp_pos _).le) H hd
  have hprod : ∀ h,∏ l ∈ range h,Real.exp (-(A0*(11/10:ℝ)^l)/2)=Real.exp (5*A0-5*(A0*(11/10)^h)) := by
    intro h
    rw [← Real.exp_sum]; congr 1
    rw [← Finset.sum_div,sum_neg_distrib,geom_partial]; ring
  simp only [hprod] at h
  have hterm : ∀ h ∈ range H,Real.exp (5*A0-5*(A0*(11/10)^h))*(ν*Real.exp (2*(A0*(11/10)^h))) ≤
      ν*Real.exp (2*A0) := by
    intro h _
    have g : A0 ≤ A0*(11/10:ℝ)^h := le_mul_of_one_le_right hA0 (one_le_pow₀ (by norm_num))
    rw [mul_left_comm,← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hν
  have hs := sum_le_sum hterm
  simp only [sum_const,card_range,nsmul_eq_mul] at hs
  linarith

end SlabHeat3D.FiniteMin
