import SlabHeat3D.M4ErateNegl
import SlabHeat3D.M4QTransfer
import SlabHeat3D.M4QRowAll

/-!
# M4: the cut readings after the row transfer are negligible

growing.tex, proof of le:gr-identities: "At each outermost reading cut at `U_*=n^{1/10000}`.
Beyond `U_*`, the cost above, multiplied by `√n`, is negligible when a new leg is read" and below
`U_*` a window of length `U_*/n` gains `U_*/n`. In `read_cut` the reading is
`β=A·brk(n,U_*)+P·(U_*/n)·srcB` with `brk(n,U_*)≤2n^{-1/200000}` (`brk_Ustar_le`). The transfer
`tq` of the rows to radius `R` pays `2c^2(2R+1)^3`. Deviation from the text: the rows are
restricted at `r_*=⌊n^{1/10^6}⌋` (four-fold `R=4r_*`), not `n^{2/10000}`, so that `(2R+1)^3≤729n^{3/10^6}`
stays below `brk`; the row errors `e^{-tr_*/2}` are still smaller than every power
(`negl_cut_err`). Then `(2R+1)^3β` is negligible when `A` and `srcB/√n` are coarse (`negl_beta`).
-/

namespace SlabHeat3D.EulerSum
open Finset Filter
noncomputable section

/-- The outermost reading cut `U_*=n^{1/10000}`. -/
def Ustar (n : ℕ) : ℝ := (n:ℝ)^((1:ℝ)/10000)

/-- The row radius `r_*=⌊n^{1/10^6}⌋`. -/
def rStar (n : ℕ) : ℕ := ⌊(n:ℝ)^((1:ℝ)/1000000)⌋₊

theorem Ustar_nonneg (n : ℕ) : 0 ≤ Ustar n := Real.rpow_nonneg (Nat.cast_nonneg _) _

theorem brk_Ustar_le {n : ℕ} (hn : 1 ≤ (n:ℝ)) : brk n (Ustar n) ≤ 2*(n:ℝ)^(-((1:ℝ)/200000)) := by
  have n0 : (0:ℝ) < n := by linarith
  have u1 : Ustar n ≤ 1+Ustar n := by linarith
  have a : (1+Ustar n)^(-((1:ℝ)/20)) ≤ (Ustar n)^(-((1:ℝ)/20)) := by
    have up : 0 < Ustar n := Real.rpow_pos_of_pos n0 _
    exact Real.rpow_le_rpow_of_nonpos up u1 (by norm_num)
  have b : (Ustar n)^(-((1:ℝ)/20)) = (n:ℝ)^(-((1:ℝ)/200000)) := by
    unfold Ustar; rw [← Real.rpow_mul n0.le]; norm_num
  have c : (n:ℝ)^(-((1:ℝ)/20)) ≤ (n:ℝ)^(-((1:ℝ)/200000)) :=
    Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  unfold brk; linarith

/-- `tq` in closed form. -/
theorem tq_eq (R : ℕ) (c δ b l : ℝ) :
    tq R c δ b l = 2*c^2*(2*(R:ℝ)+1)^3*b+2*c*δ*l := by
  unfold tq
  have e : c^2*((2*(R:ℝ)+1)^3*(2*(c^2*((2*(R:ℝ)+1)^3*2)))) = (2*c^2*(2*(R:ℝ)+1)^3)^2 := by ring
  rw [e,Real.sqrt_sq (by positivity)]; ring

theorem fourR_le {n : ℕ} (hn : 1 ≤ (n:ℝ)) :
    (2*((rStar n+rStar n+(rStar n+rStar n):ℕ):ℝ)+1)^3 ≤ 729*(n:ℝ)^((3:ℝ)/1000000) := by
  have n0 : (0:ℝ) ≤ n := by linarith
  set a := (n:ℝ)^((1:ℝ)/1000000)
  have a1 : 1 ≤ a := Real.one_le_rpow hn (by norm_num)
  have r1 : (rStar n:ℝ) ≤ a := Nat.floor_le (by positivity)
  have h : 2*((rStar n+rStar n+(rStar n+rStar n):ℕ):ℝ)+1 ≤ 9*a := by push_cast; linarith
  have h3 := pow_le_pow_left₀ (by positivity) h 3
  have e : (9*a)^3 = 729*(n:ℝ)^((3:ℝ)/1000000) := by
    rw [mul_pow,← Real.rpow_natCast a,← Real.rpow_mul n0]; norm_num
  linarith

variable (nS : ℕ → ℕ)

theorem Coarse.abs' {f : ℕ → ℝ} (hf : Coarse nS f) : Coarse nS (fun j => |f j|) :=
  hf.mono (Eventually.of_forall fun j => by rw [abs_abs])

/-- **The transferred cut reading is negligible.** -/
theorem negl_beta (hn : Tendsto nS atTop atTop) (AS sS : ℕ → ℝ) (hA : Coarse nS AS) (hs : Coarse nS sS) (P : ℝ) :
    Negl nS (fun j => (2*((rStar (nS j)+rStar (nS j)+(rStar (nS j)+rStar (nS j)):ℕ):ℝ)+1)^3*
      (AS j*brk (nS j) (Ustar (nS j))+P*(Ustar (nS j)/nS j)*(Real.sqrt (nS j)*sS j))) := by
  have hg : Coarse nS (fun j => 1458*|AS j|+729*|P| *|sS j|) :=
    ((Coarse.const hn 1458).mul hn (Coarse.abs' nS hA)).add hn
      ((Coarse.const hn (729*|P|)).mul hn (Coarse.abs' nS hs))
  refine (((negl_rpow (nS:=nS) ((2:ℝ)/1000000) (by norm_num)).mul_coarse hn hg)).mono ?_
  filter_upwards [npos_eventually hn] with j h1
  set x := (nS j:ℝ)
  have x0 : 0 < x := by linarith
  set Q := (2*((rStar (nS j)+rStar (nS j)+(rStar (nS j)+rStar (nS j)):ℕ):ℝ)+1)^3
  have Q0 : 0 ≤ Q := by positivity
  have hQ : Q ≤ 729*x^((3:ℝ)/1000000) := fourR_le h1
  have hb := brk_Ustar_le h1
  have b0 : 0 ≤ brk (nS j) (Ustar (nS j)) := brk_nonneg _ (Ustar_nonneg _)
  have hU : Ustar (nS j)/x*Real.sqrt x = x^((1:ℝ)/10000-1/2) := by
    unfold Ustar
    rw [Real.sqrt_eq_rpow,div_mul_eq_mul_div,← Real.rpow_add x0,
      show (1:ℝ)/10000+1/2 = ((1:ℝ)/10000-1/2)+1 by norm_num,Real.rpow_add x0,Real.rpow_one,mul_div_assoc,
      div_self x0.ne',mul_one]
  have e1 : x^((3:ℝ)/1000000)*x^(-((1:ℝ)/200000)) = x^(-((2:ℝ)/1000000)) := by
    rw [← Real.rpow_add x0]; norm_num
  have e2 : x^((3:ℝ)/1000000)*x^((1:ℝ)/10000-1/2) ≤ x^(-((2:ℝ)/1000000)) := by
    rw [← Real.rpow_add x0]; exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  have p3 : 0 ≤ x^((3:ℝ)/1000000) := by positivity
  have pm : 0 ≤ x^(-((2:ℝ)/1000000)) := by positivity
  have pU : 0 ≤ x^((1:ℝ)/10000-1/2) := by positivity
  have pb : 0 ≤ x^(-((1:ℝ)/200000)) := by positivity
  -- bound the reading
  have t1 : |AS j*brk (nS j) (Ustar (nS j))| ≤ |AS j| *(2*x^(-((1:ℝ)/200000))) := by
    rw [abs_mul,abs_of_nonneg b0]; exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)
  have t2 : |P*(Ustar (nS j)/x)*(Real.sqrt x*sS j)| = |P| *|sS j| *x^((1:ℝ)/10000-1/2) := by
    rw [show P*(Ustar (nS j)/x)*(Real.sqrt x*sS j) = P*sS j*(Ustar (nS j)/x*Real.sqrt x) by ring,hU,
      abs_mul,abs_mul,abs_of_nonneg pU]
  have hβ : |AS j*brk (nS j) (Ustar (nS j))+P*(Ustar (nS j)/x)*(Real.sqrt x*sS j)| ≤
      |AS j| *(2*x^(-((1:ℝ)/200000)))+|P| *|sS j| *x^((1:ℝ)/10000-1/2) :=
    (abs_add_le _ _).trans (add_le_add t1 t2.le)
  rw [abs_mul,abs_of_nonneg Q0,abs_of_nonneg (mul_nonneg pm (by positivity))]
  have hQ' : Q*(|AS j| *(2*x^(-((1:ℝ)/200000)))+|P| *|sS j| *x^((1:ℝ)/10000-1/2)) ≤
      729*x^((3:ℝ)/1000000)*(|AS j| *(2*x^(-((1:ℝ)/200000)))+|P| *|sS j| *x^((1:ℝ)/10000-1/2)) :=
    mul_le_mul_of_nonneg_right hQ (by positivity)
  have hm := mul_le_mul_of_nonneg_left hβ Q0
  have r1 : 729*x^((3:ℝ)/1000000)*(|AS j| *(2*x^(-((1:ℝ)/200000)))) = 1458*|AS j| *x^(-((2:ℝ)/1000000)) := by
    rw [← e1]; ring
  have r2 : 729*x^((3:ℝ)/1000000)*(|P| *|sS j| *x^((1:ℝ)/10000-1/2)) ≤ 729*|P| *|sS j| *x^(-((2:ℝ)/1000000)) := by
    have := mul_le_mul_of_nonneg_left e2 (show 0 ≤ 729*|P| *|sS j| by positivity)
    linarith
  nlinarith

/-- **The row errors at `r_*` are smaller than every power of `n`.** -/
theorem negl_cut_err (hn : Tendsto nS atTop atTop) {t L : ℝ} (ht : 0<t) (hL : 0<L) (c : ℝ) :
    ∀ᶠ j in atTop,cutErr t L (rStar (nS j)) ≤ (nS j:ℝ)^(-c) := by
  set a : ℝ := 1/1000000
  set G := L*(2*(2*(1+1/(t/2)))^3)
  have G0 : 0 < G := by positivity
  set c' := |c|+1
  have hN : Tendsto (fun j => (nS j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have ho := ((isLittleO_log_rpow_atTop (show (0:ℝ) < a by norm_num)).bound
    (show (0:ℝ) < t/(4*c') by positivity)).filter_mono le_rfl
  have h1 := hN.eventually ho
  have h2 := (((tendsto_rpow_atTop (show (0:ℝ) < a by norm_num)).comp hN).eventually
    (eventually_ge_atTop (4*(|Real.log G|+t/2+1)/t)))
  filter_upwards [h1,h2,npos_eventually hn] with j hj1 hj2 hj3
  set x := (nS j:ℝ)
  have x0 : 0 < x := by linarith
  have l0 : 0 ≤ Real.log x := Real.log_nonneg hj3
  have xa0 : 0 ≤ x^a := by positivity
  simp only [Function.comp,Real.norm_eq_abs,abs_of_nonneg l0,abs_of_nonneg xa0] at hj1 hj2
  have r1 : x^a-1 ≤ (rStar (nS j):ℝ) := by
    have := Nat.lt_floor_add_one (x^a); unfold rStar; linarith
  have hb1 : c'*Real.log x ≤ t/4*x^a := by
    have := mul_le_mul_of_nonneg_left hj1 (show 0 ≤ c' by positivity)
    have c0 : c' ≠ 0 := by positivity
    have e : c'*(t/(4*c')*x^a) = t/4*x^a := by field_simp
    linarith
  have hb2 : |Real.log G|+t/2+1 ≤ t/4*x^a := by
    have := (div_le_iff₀ ht).1 hj2; linarith
  have key : Real.log G+c*Real.log x ≤ t*(rStar (nS j):ℝ)/2 := by
    have : c*Real.log x ≤ c'*Real.log x :=
      mul_le_mul_of_nonneg_right (by simp only [c']; linarith [le_abs_self c]) l0
    have := le_abs_self (Real.log G)
    have := mul_le_mul_of_nonneg_left r1 ht.le
    nlinarith
  have e : cutErr t L (rStar (nS j)) = Real.exp (Real.log G+(-t*(rStar (nS j):ℝ)/2)) := by
    rw [Real.exp_add,Real.exp_log G0]; unfold cutErr; simp only [G]; ring
  rw [e,Real.rpow_def_of_pos x0]
  exact Real.exp_le_exp.2 (by nlinarith)

/-- The row-norm constant at error level `E`. -/
def rowCmax (ν E : ℝ) : ℝ :=
  let K := max (forwardCost ν 1) (1+1/ν)
  (K*driftCost ν 1+(driftCost ν 1+K+E+1)*E)*(forwardCost ν 1+E)*(1+1/ν)+K*driftCost ν 1

/-- The row-error factor at error level `E`. -/
def rowDc (ν E : ℝ) : ℝ :=
  let K := max (forwardCost ν 1) (1+1/ν)
  ((driftCost ν 1+K+E+1)*forwardCost ν 1+K*driftCost ν 1+(driftCost ν 1+K+E+1)*E)*(1+1/ν)

theorem rowAllE_le {ν e E : ℝ} (e0 : 0 ≤ e) (eE : e ≤ E) :
    rowAllE ν e e e ≤ (driftCost ν 1+max (forwardCost ν 1) (1+1/ν)+E+1)*e := by
  unfold rowAllE; rw [max_self]
  have := mul_le_mul_of_nonneg_right eE e0
  nlinarith

theorem rowAllE_nonneg {ν e : ℝ} (p : 0<ν) (e0 : 0 ≤ e) : 0 ≤ rowAllE ν e e e := by
  have d1 := drift_cost_one (ν:=ν) (zero_le_one (α:=ℝ))
  unfold rowAllE; rw [max_self]
  have : 0 ≤ max (forwardCost ν 1) (1+1/ν) := le_trans (by positivity) (le_max_right _ _)
  positivity

/-- **`rowAllC` is bounded uniformly in the error.** -/
theorem rowAllC_le {ν e E : ℝ} (p : 0<ν) (e0 : 0 ≤ e) (eE : e ≤ E) : rowAllC ν e e e ≤ rowCmax ν E := by
  have d1 := drift_cost_one (ν:=ν) (zero_le_one (α:=ℝ))
  have f1 := forward_cost_one (ν:=ν) (zero_le_one (α:=ℝ))
  have K0 : 0 ≤ max (forwardCost ν 1) (1+1/ν) := le_trans (by positivity) (le_max_right _ _)
  have hE := rowAllE_le (ν:=ν) e0 eE
  have hE0 := rowAllE_nonneg p e0
  have E0 : 0 ≤ E := e0.trans eE
  unfold rowAllC rowC rowCmax
  simp only
  have a : rowAllE ν e e e ≤ (driftCost ν 1+max (forwardCost ν 1) (1+1/ν)+E+1)*E :=
    hE.trans (mul_le_mul_of_nonneg_left eE (by positivity))
  have b : max (forwardCost ν 1) (1+1/ν)*driftCost ν 1+rowAllE ν e e e ≤
      max (forwardCost ν 1) (1+1/ν)*driftCost ν 1+(driftCost ν 1+max (forwardCost ν 1) (1+1/ν)+E+1)*E := by linarith
  have c : forwardCost ν 1+e ≤ forwardCost ν 1+E := by linarith
  have := mul_le_mul b c (by linarith) (by positivity)
  have := mul_le_mul_of_nonneg_right this (show (0:ℝ) ≤ 1+1/ν by positivity)
  linarith

/-- **`rowAllD≤rowDc·e`.** -/
theorem rowAllD_le {ν e E : ℝ} (p : 0<ν) (e0 : 0 ≤ e) (eE : e ≤ E) : rowAllD ν e e e ≤ rowDc ν E*e := by
  have d1 := drift_cost_one (ν:=ν) (zero_le_one (α:=ℝ))
  have f1 := forward_cost_one (ν:=ν) (zero_le_one (α:=ℝ))
  have K0 : 0 ≤ max (forwardCost ν 1) (1+1/ν) := le_trans (by positivity) (le_max_right _ _)
  have hE := rowAllE_le (ν:=ν) e0 eE
  have hE0 := rowAllE_nonneg p e0
  set R := rowAllE ν e e e
  set K := max (forwardCost ν 1) (1+1/ν)
  set D := driftCost ν 1
  set F := forwardCost ν 1
  have a : R*F ≤ (D+K+E+1)*F*e := by nlinarith [mul_le_mul_of_nonneg_right hE (show 0 ≤ F by linarith)]
  have b : (K*D+R)*e ≤ (K*D+(D+K+E+1)*E)*e := by
    have : R ≤ (D+K+E+1)*E := hE.trans (mul_le_mul_of_nonneg_left eE (by linarith))
    exact mul_le_mul_of_nonneg_right (by linarith) e0
  unfold rowAllD rowDc
  simp only
  have hν : (0:ℝ) ≤ 1+1/ν := by positivity
  have := mul_le_mul_of_nonneg_right (add_le_add a b) hν
  calc (R*F+(K*D+R)*e)*(1+1/ν) ≤ ((D+K+E+1)*F*e+(K*D+(D+K+E+1)*E)*e)*(1+1/ν) := this
    _ = ((D+K+E+1)*F+K*D+(D+K+E+1)*E)*(1+1/ν)*e := by ring

theorem cutErr_le_zero {t L : ℝ} (ht : 0<t) (hL : 0 ≤ L) (r : ℕ) : cutErr t L r ≤ cutErr t L 0 := by
  unfold cutErr
  have : Real.exp (-t*(r:ℝ)/2) ≤ Real.exp (-t*((0:ℕ):ℝ)/2) :=
    Real.exp_le_exp.2 (by have := (Nat.cast_nonneg (α:=ℝ) r); push_cast; nlinarith)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hL) (by positivity)

theorem cutErr_nonneg {t L : ℝ} (ht : 0<t) (hL : 0 ≤ L) (r : ℕ) : 0 ≤ cutErr t L r := by
  unfold cutErr; positivity

end
end SlabHeat3D.EulerSum
