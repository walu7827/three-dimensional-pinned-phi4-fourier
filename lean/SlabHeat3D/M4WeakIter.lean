import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic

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

/-- **The single step of le:gr-weak after the choice `h=ne^{-2A}`.**
Paper: `d_i(x)≤E_i[h^{-1/2}+ε+√h/n+ε√h d_{i+2}(x)]`; with `h=ne^{-2A_i}`,
`ε≤L/√n` (as `nε²→ℓ`) and `A_i` absorbing `log E_i` and the fixed constants,
i.e. `E(2+L)≤e^{A/2}`, this gives `d_i≤n^{-1/2}e^{2A_i}+e^{-A_i/2}d_{i+2}`. -/
theorem weak_step_absorb {E L ε n A d d2 : ℝ} (hn : 0<n) (hA : 0 ≤ A) (hE : 0 ≤ E) (hL : 0 ≤ L)
    (hε0 : 0 ≤ ε) (hε : ε ≤ L/Real.sqrt n) (hd2 : 0 ≤ d2) (hEA : E*(2+L) ≤ Real.exp (A/2))
    (hd : d ≤ E*((Real.sqrt (n*Real.exp (-(2*A))))⁻¹+ε+Real.sqrt (n*Real.exp (-(2*A)))/n+
      ε*Real.sqrt (n*Real.exp (-(2*A)))*d2)) :
    d ≤ (Real.sqrt n)⁻¹*Real.exp (2*A)+Real.exp (-A/2)*d2 := by
  have sn : 0<Real.sqrt n := Real.sqrt_pos.mpr hn
  have sh : Real.sqrt (n*Real.exp (-(2*A)))=Real.sqrt n*Real.exp (-A) := by
    have : Real.exp (-(2*A))=Real.exp (-A)^2 := by rw [sq,← Real.exp_add]; ring_nf
    rw [Real.sqrt_mul hn.le,this,Real.sqrt_sq (Real.exp_pos _).le]
  have rh : (Real.sqrt (n*Real.exp (-(2*A))))⁻¹=(Real.sqrt n)⁻¹*Real.exp A := by
    rw [sh,mul_inv,← Real.exp_neg,neg_neg]
  rw [rh,sh] at hd
  have hnn : Real.sqrt n*Real.sqrt n=n := Real.mul_self_sqrt hn.le
  have e1 : Real.sqrt n*Real.exp (-A)/n=(Real.sqrt n)⁻¹*Real.exp (-A) := by
    generalize Real.sqrt n=r at hnn sn ⊢
    subst hnn; field_simp
  rw [e1] at hd
  have eA : Real.exp (-A) ≤ Real.exp A := Real.exp_le_exp.mpr (by linarith)
  have eA2 : Real.exp (A/2)*Real.exp A=Real.exp (A/2+A) := (Real.exp_add _ _).symm
  have eA3 : Real.exp (A/2+A) ≤ Real.exp (2*A) := Real.exp_le_exp.mpr (by linarith)
  have eA4 : Real.exp (A/2)*Real.exp (-A)=Real.exp (-A/2) := by rw [← Real.exp_add]; ring_nf
  have hεn : ε*Real.sqrt n ≤ L := by rwa [le_div_iff₀ sn] at hε
  have i1 : ε ≤ L*((Real.sqrt n)⁻¹*Real.exp A) := by
    calc ε ≤ L/Real.sqrt n := hε
      _ = L*(Real.sqrt n)⁻¹*1 := by ring
      _ ≤ L*(Real.sqrt n)⁻¹*Real.exp A := by gcongr; exact Real.one_le_exp hA
      _ = _ := by ring
  have i2 : (Real.sqrt n)⁻¹*Real.exp (-A) ≤ (Real.sqrt n)⁻¹*Real.exp A :=
    mul_le_mul_of_nonneg_left eA (by positivity)
  have i3 : ε*(Real.sqrt n*Real.exp (-A))*d2 ≤ L*Real.exp (-A)*d2 := by
    have : ε*(Real.sqrt n*Real.exp (-A))=(ε*Real.sqrt n)*Real.exp (-A) := by ring
    rw [this]; gcongr
  set u := (Real.sqrt n)⁻¹*Real.exp A
  have hu : 0 ≤ u := by positivity
  have step : d ≤ E*(2+L)*u+E*L*Real.exp (-A)*d2 := by
    calc d ≤ E*(u+ε+(Real.sqrt n)⁻¹*Real.exp (-A)+ε*(Real.sqrt n*Real.exp (-A))*d2) := hd
      _ ≤ E*(u+L*u+u+L*Real.exp (-A)*d2) := by gcongr
      _ = _ := by ring
  have t1 : E*(2+L)*u ≤ (Real.sqrt n)⁻¹*Real.exp (2*A) := by
    calc E*(2+L)*u ≤ Real.exp (A/2)*u := by gcongr
      _ = (Real.sqrt n)⁻¹*(Real.exp (A/2)*Real.exp A) := by ring
      _ ≤ _ := by rw [eA2]; gcongr
  have t2 : E*L*Real.exp (-A)*d2 ≤ Real.exp (-A/2)*d2 := by
    have : E*L ≤ Real.exp (A/2) := by nlinarith
    calc E*L*Real.exp (-A)*d2 ≤ Real.exp (A/2)*Real.exp (-A)*d2 := by gcongr
      _ = _ := by rw [eA4]
  linarith

/-- **The step count of le:gr-weak.** Paper: "use … `A_i=C_1(k+1)^5(11/10)^{h'}`
… up to the last index with `A_i≤L_n/4`. This takes at most `20log(2+L_n)`
steps." If `4A_0≥1` and `A_0(11/10)^H≤L/4`, then `H≤20log(2+L)`. -/
theorem weak_steps_le {A0 L : ℝ} (hA0 : 1 ≤ 4*A0) (H : ℕ) (hH : A0*(11/10:ℝ)^H ≤ L/4) :
    (H:ℝ) ≤ 20*Real.log (2+L) := by
  have hA : 0<A0 := by linarith
  have hp : (11/10:ℝ)^H ≤ L := by
    have : (11/10:ℝ)^H ≤ L/(4*A0) := by rw [le_div_iff₀ (by linarith)]; nlinarith
    exact this.trans (div_le_self (by nlinarith [pow_pos (by norm_num : (0:ℝ)<11/10) H]) hA0)
  have hL : 0<L := lt_of_lt_of_le (pow_pos (by norm_num) H) hp
  have l1 : (H:ℝ)*Real.log (11/10) ≤ Real.log L := by
    rw [← Real.log_pow]; exact Real.log_le_log (pow_pos (by norm_num) H) hp
  have l2 : (1:ℝ)/11 ≤ Real.log (11/10) := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<11/10); norm_num at this ⊢; linarith
  have l3 : Real.log L ≤ Real.log (2+L) := Real.log_le_log hL (by linarith)
  have l4 : 0 ≤ Real.log (2+L) := Real.log_nonneg (by linarith)
  have hH0 : (0:ℝ) ≤ H := Nat.cast_nonneg _
  nlinarith

/-- **All degrees stay inside `W`.** Paper: "so all degrees stay inside `W` by
the definition of `d_*`". Starting at `j≤4k+12` and taking at most
`20log(2+L)` steps of two degrees (plus the last reading two above), the
degree is at most `d_*-2` with `d_*=2⌈10k+1000log(2+L)⌉`. -/
theorem weak_degree_in_W {k L j H : ℝ} (hk : 0 ≤ k) (hL : 0 ≤ L) (hj : j ≤ 4*k+12)
    (hH : H ≤ 20*Real.log (2+L)) :
    j+2*(H+1) ≤ 2*(⌈10*k+1000*Real.log (2+L)⌉₊:ℝ)-2 := by
  have l2 : (1:ℝ)/2 ≤ Real.log (2+L) := by
    have := Real.one_sub_inv_le_log_of_pos (by linarith : (0:ℝ)<2+L)
    have : (2+L)⁻¹ ≤ 1/2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; norm_num; linarith
    linarith
  have hc := Nat.le_ceil (10*k+1000*Real.log (2+L))
  nlinarith

end SlabHeat3D.FiniteMin
