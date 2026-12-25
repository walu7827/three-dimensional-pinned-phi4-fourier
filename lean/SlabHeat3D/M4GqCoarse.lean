import SlabHeat3D.M4DiagQBound
import SlabHeat3D.M4AsympDeg

/-!
# M4: the diagonal coarse factor `Gq` is `(1+ρ)C_L e^{K(k+4)^4}`

growing.tex, proof of le:gr-coarse: the Gram constants `e^{C(j+3)^4}` are within the coarse
budget since `d_*=O(k)`. Each constant of `Gq` (costs, cross and test costs, `3^{k+2}`, factorials,
chart exponentials) is bounded by `e^{c(k+4)^4}`, so `Gq≤(1+ρ)C_L e^{K_ν(k+4)^4}` (`Gq_le_exp`).
Along a sequence with `k+4≤A(mStar n+1)` and coarse `ρ` this is a coarse factor (`coarse_Gq`).
-/

namespace SlabHeat3D.EulerSum
open Finset Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem le_exp_self' (x : ℝ) : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]

/-- Powers of `t≥1` below `t^4`. -/
theorem t_pow_le {t : ℝ} (ht : 1 ≤ t) {p : ℕ} (hp : p ≤ 4) : t^p ≤ t^4 := pow_le_pow_right₀ ht hp

/-- A constant `0≤c` is at most `e^{ct^4}` for `t≥1`... as `c≤e^c≤e^{ct^4}`. -/
theorem const_le_exp {c t : ℝ} (hc : 0 ≤ c) (ht : 1 ≤ t) : c ≤ Real.exp (c*t^4) := by
  refine (le_exp_self' c).trans (Real.exp_le_exp.2 ?_)
  have : 1 ≤ t^4 := one_le_pow₀ ht
  nlinarith

theorem lin_le_exp {a t x : ℝ} (ha : 0 ≤ a) (ht : 1 ≤ t) (hx : x ≤ a*t) : x ≤ Real.exp (a*t^4) := by
  refine hx.trans ((le_exp_self' _).trans (Real.exp_le_exp.2 ?_))
  have := t_pow_le ht (p:=1) (by norm_num)
  rw [pow_one] at this
  exact mul_le_mul_of_nonneg_left this ha

theorem exp_mul_exp (a b t : ℝ) : Real.exp (a*t^4)*Real.exp (b*t^4)=Real.exp ((a+b)*t^4) := by
  rw [← Real.exp_add]; ring_nf

variable {ν : ℝ} (p : 0<ν)

/-- The chart and grade exponents are nonnegative. -/
theorem chartE_nonneg : 0 ≤ chartExponent ν 1 (variationExponent ν 1) := by
  have := variation_base_one ν 1
  have := forward_cost_one (ν:=ν) (zero_le_one (α:=ℝ))
  unfold chartExponent variationExponent; linarith

theorem gradeE_nonneg : 0 ≤ gradeExponent ν 1 := by
  unfold gradeExponent; linarith [le_max_left 0 (degreeExponent ν 1)]

/-- `testCost194 ν (k+1)≤e^{(5+2ch+2gr)t^4}`, `t=k+4`. -/
theorem testCost_le (k : ℕ) :
    testCost194 ν (k+1) ≤ Real.exp ((5+2*chartExponent ν 1 (variationExponent ν 1)+2*gradeExponent ν 1)*((k:ℝ)+4)^4) := by
  set t := (k:ℝ)+4 with htd
  set ch := chartExponent ν 1 (variationExponent ν 1)
  set gr := gradeExponent ν 1
  have ch0 : 0 ≤ ch := chartE_nonneg
  have gr0 : 0 ≤ gr := gradeE_nonneg
  have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have t1 : 1 ≤ t := by rw [htd]; linarith
  have t4 : 1 ≤ t^4 := one_le_pow₀ t1
  have t24 := t_pow_le t1 (p:=2) (by norm_num)
  have s1 : (((k+1+1:ℕ):ℝ)+1) ≤ t := by push_cast; linarith
  have s2 : (((k+1+1+1:ℕ):ℝ)+1) ≤ t := by push_cast; linarith
  have q1 : (((k+1+1:ℕ):ℝ)+1)^2 ≤ t^4 := (pow_le_pow_left₀ (by positivity) s1 2).trans t24
  have q2 : (((k+1+1+1:ℕ):ℝ)+1)^2 ≤ t^4 := (pow_le_pow_left₀ (by positivity) s2 2).trans t24
  have f1 : ((k+1+1).factorial:ℝ) ≤ Real.exp (t^4) := by
    refine (fact_le_exp_sq _).trans (Real.exp_le_exp.2 ?_)
    have : ((k+1+1:ℕ):ℝ) ≤ t := by push_cast; linarith
    exact (pow_le_pow_left₀ (by positivity) this 2).trans t24
  have e1 : Real.exp (ch*(((k+1+1:ℕ):ℝ)+1)^2)^2 ≤ Real.exp ((2*ch)*t^4) := by
    rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.2 ?_; push_cast
    nlinarith [mul_le_mul_of_nonneg_left q1 ch0]
  have e2 : Real.exp (gr*(((k+1+1+1:ℕ):ℝ)+1)^2)^2 ≤ Real.exp ((2*gr)*t^4) := by
    rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.2 ?_; push_cast
    nlinarith [mul_le_mul_of_nonneg_left q2 gr0]
  have c8 : (8:ℝ) ≤ Real.exp (3*t^4) := by
    refine le_trans ?_ (Real.exp_le_exp.2 (show (3:ℝ) ≤ 3*t^4 by linarith))
    have e2 : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h3 : Real.exp 3 = Real.exp 1^3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h3]
    have := pow_le_pow_left₀ (by norm_num) e2 3
    norm_num at this ⊢; linarith
  have lt : ((k+1+1:ℕ):ℝ) ≤ Real.exp (1*t^4) := lin_le_exp zero_le_one t1 (by push_cast; linarith)
  set E := Real.exp ((5+2*ch+2*gr)*t^4)
  have inner : 8*((k+1+1).factorial:ℝ)*Real.exp (ch*(((k+1+1:ℕ):ℝ)+1)^2)^2+
      ((k+1+1:ℕ):ℝ)*Real.exp (gr*(((k+1+1+1:ℕ):ℝ)+1)^2)^2 ≤ E := by
    have a : 8*((k+1+1).factorial:ℝ)*Real.exp (ch*(((k+1+1:ℕ):ℝ)+1)^2)^2 ≤ Real.exp ((4+2*ch)*t^4) := by
      have := mul_le_mul (mul_le_mul c8 f1 (by positivity) (by positivity)) e1 (by positivity) (by positivity)
      refine this.trans (le_of_eq ?_)
      rw [← Real.exp_add,← Real.exp_add]; ring_nf
    have b : ((k+1+1:ℕ):ℝ)*Real.exp (gr*(((k+1+1+1:ℕ):ℝ)+1)^2)^2 ≤ Real.exp ((1+2*gr)*t^4) :=
      (mul_le_mul lt e2 (by positivity) (by positivity)).trans (le_of_eq (exp_mul_exp _ _ _ |>.trans (by ring_nf)))
    have a' : Real.exp ((4+2*ch)*t^4) ≤ Real.exp ((4+2*ch+2*gr)*t^4) := Real.exp_le_exp.2 (by nlinarith)
    have b' : Real.exp ((1+2*gr)*t^4) ≤ Real.exp ((4+2*ch+2*gr)*t^4) := Real.exp_le_exp.2 (by nlinarith)
    have two : 2*Real.exp ((4+2*ch+2*gr)*t^4) ≤ E := by
      have : (2:ℝ) ≤ Real.exp (1*t^4) := by
        refine le_trans ?_ (Real.exp_le_exp.2 (show (1:ℝ) ≤ 1*t^4 by linarith))
        linarith [Real.exp_one_gt_d9]
      refine (mul_le_mul_of_nonneg_right this (Real.exp_pos _).le).trans (le_of_eq ?_)
      rw [exp_mul_exp]; show _ = Real.exp ((5+2*ch+2*gr)*t^4); congr 1; ring
    linarith
  have E1 : 1 ≤ E := Real.one_le_exp (by positivity)
  unfold testCost194
  calc Real.sqrt _ ≤ Real.sqrt E := Real.sqrt_le_sqrt inner
    _ ≤ E := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith

theorem mexp {a b x y t : ℝ} (_ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : a ≤ Real.exp (x*t^4)) (h2 : b ≤ Real.exp (y*t^4)) :
    a*b ≤ Real.exp ((x+y)*t^4) :=
  (mul_le_mul h1 h2 hb (Real.exp_pos _).le).trans (le_of_eq (exp_mul_exp x y t))

theorem exp_le_exp_of {x y t : ℝ} (h : x ≤ y) (ht : 1 ≤ t) {a : ℝ} (ha : a ≤ Real.exp (x*t^4)) :
    a ≤ Real.exp (y*t^4) :=
  ha.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h (by positivity)))

/-- `fc^{k+3}≤e^{fc·t^4}`. -/
theorem fc_pow_le (k : ℕ) : forwardCost ν 1^(k+3) ≤ Real.exp (forwardCost ν 1*((k:ℝ)+4)^4) := by
  have f1 := forward_cost_one (ν:=ν) (zero_le_one (α:=ℝ))
  have t1 : (1:ℝ) ≤ (k:ℝ)+4 := by have := (Nat.cast_nonneg (α:=ℝ) k); linarith
  have h := pow_le_pow_left₀ (by linarith) (le_exp_self' (forwardCost ν 1)) (k+3)
  rw [← Real.exp_nat_mul] at h
  refine h.trans (Real.exp_le_exp.2 ?_)
  have : ((k+3:ℕ):ℝ) ≤ ((k:ℝ)+4)^4 := by
    have := t_pow_le t1 (p:=1) (by norm_num); rw [pow_one] at this; push_cast; linarith
  nlinarith

include p in
/-- `W=costM(k+3)fc^{k+3}≤e^{(2fc+8C_b)t^4}`. -/
theorem W_le (k : ℕ) : costM ν (k+3)*forwardCost ν 1^(k+3) ≤
    Real.exp ((2*forwardCost ν 1+8*budC ν)*((k:ℝ)+4)^4) := by
  set t := (k:ℝ)+4 with htd
  have f1 := forward_cost_one (ν:=ν) (zero_le_one (α:=ℝ))
  have b0 := budC_nonneg p
  have t1 : (1:ℝ) ≤ t := by have := (Nat.cast_nonneg (α:=ℝ) k); rw [htd]; linarith
  have fp := fc_pow_le (ν:=ν) k
  have eb : Real.exp (budC ν*(2*((k+3:ℕ):ℝ)+1)^3) ≤ Real.exp ((8*budC ν)*t^4) := by
    refine Real.exp_le_exp.2 ?_
    have a : 2*((k+3:ℕ):ℝ)+1 ≤ 2*t := by push_cast; rw [htd]; linarith
    have b := pow_le_pow_left₀ (by positivity) a 3
    have c := t_pow_le t1 (p:=3) (by norm_num)
    have : (2*((k+3:ℕ):ℝ)+1)^3 ≤ 8*t^4 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this b0]
  unfold costM
  have h := mexp (by positivity) (by positivity) (mexp (by positivity) (by positivity) fp eb) fp
  exact h.trans (le_of_eq (by rw [htd]; ring_nf))

/-- The exponent constant of the cross cost. -/
def crossE (ν : ℝ) : ℝ :=
  11+driftCost ν 1+(5+2*chartExponent ν 1 (variationExponent ν 1)+2*gradeExponent ν 1)

theorem crossCost_le (k : ℕ) : crossCost194 ν (k+1) ≤ Real.exp (crossE ν*((k:ℝ)+4)^4) := by
  set t := (k:ℝ)+4 with htd
  have k0 := (Nat.cast_nonneg (α:=ℝ) k)
  have t1 : (1:ℝ) ≤ t := by rw [htd]; linarith
  have d1 := drift_cost_one (ν:=ν) (zero_le_one (α:=ℝ))
  have a1 : 1+2*((k+1+1+1:ℕ):ℝ) ≤ Real.exp (3*t^4) := lin_le_exp (by norm_num) t1 (by push_cast; rw [htd]; linarith)
  have a2 : driftCost ν 1 ≤ Real.exp (driftCost ν 1*t^4) := const_le_exp (by linarith) t1
  have a3 := testCost_le (ν:=ν) k
  have a4 : Real.sqrt (8+8*((k+1+1:ℕ):ℝ)) ≤ Real.exp (8*t^4) := by
    have h1 : (1:ℝ) ≤ 8+8*((k+1+1:ℕ):ℝ) := by
      have := (Nat.cast_nonneg (α:=ℝ) (k+1+1)); linarith
    have h2 : 8+8*((k+1+1:ℕ):ℝ) ≤ 8*t := by push_cast; rw [htd]; linarith
    exact (Real.sqrt_le_iff.2 ⟨by linarith,by nlinarith⟩).trans (lin_le_exp (by norm_num) t1 h2)
  have tc0 : 0 ≤ testCost194 ν (k+1) := Real.sqrt_nonneg _
  unfold crossCost194
  have h := mexp (by positivity) (Real.sqrt_nonneg _)
    (mexp (by positivity) tc0 (mexp (by positivity) (by linarith) a1 a2) a3) a4
  exact h.trans (le_of_eq (by unfold crossE; ring_nf))

/-- The exponent `K_ν` of `Gq`. -/
def gqE (ν : ℝ) : ℝ :=
  crossE ν+(2*forwardCost ν 1+8*budC ν)+driftCost ν 1+forceGapCost ν^2+forceGapCost ν+
    chartExponent ν 1 (variationExponent ν 1)+(1+1/ν)^2+14

set_option maxHeartbeats 1000000 in
include p in
/-- **`Gq≤(1+ρ)C_L e^{K_ν(k+4)^4}`.** -/
theorem Gq_le_exp {ρ CL : ℝ} (ρ0 : 0 ≤ ρ) (CL1 : 1 ≤ CL) (k : ℕ) :
    Gq ν ρ k CL ≤ (1+ρ)*CL*Real.exp (gqE ν*((k:ℝ)+4)^4) := by
  set t := (k:ℝ)+4 with htd
  have k0 := (Nat.cast_nonneg (α:=ℝ) k)
  have t1 : (1:ℝ) ≤ t := by rw [htd]; linarith
  have t4 : 1 ≤ t^4 := one_le_pow₀ t1
  have d1 := drift_cost_one (ν:=ν) (zero_le_one (α:=ℝ))
  have f1 := forward_cost_one (ν:=ν) (zero_le_one (α:=ℝ))
  have g0 := force_gap_cost_nonneg p
  have b0 := budC_nonneg p
  have ch0 : 0 ≤ chartExponent ν 1 (variationExponent ν 1) := chartE_nonneg
  have gr0 : 0 ≤ gradeExponent ν 1 := gradeE_nonneg
  have cE0 : 0 ≤ crossE ν := by unfold crossE; positivity
  set m : ℝ := (k:ℝ)+3 with hm
  set W := costM ν (k+3)*forwardCost ν 1^(k+3) with hW
  set K0 := gqE ν-4
  have m0 : 0 ≤ m := by rw [hm]; positivity
  have W0 : 0 ≤ W := by rw [hW]; unfold costM; positivity
  have mE : m ≤ Real.exp (1*t^4) := lin_le_exp zero_le_one t1 (by rw [hm,htd]; linarith)
  have m2E : m^2 ≤ Real.exp (2*t^4) := by
    rw [sq]; exact (mexp m0 m0 mE mE).trans (le_of_eq (by ring_nf))
  have WE : W ≤ Real.exp ((2*forwardCost ν 1+8*budC ν)*t^4) := W_le p k
  have crE : crossCost194 ν (k+1) ≤ Real.exp (crossE ν*t^4) := crossCost_le k
  have cr0 := cross_cost_pos194 ν (k+1)
  have drE : driftCost ν 1 ≤ Real.exp (driftCost ν 1*t^4) := const_le_exp (by linarith) t1
  have fgE : forceGapCost ν ≤ Real.exp (forceGapCost ν*t^4) := const_le_exp g0 t1
  have fg2E : forceGapCost ν^2 ≤ Real.exp (forceGapCost ν^2*t^4) := const_le_exp (by positivity) t1
  have nuE : (1+1/ν)^2 ≤ Real.exp ((1+1/ν)^2*t^4) := const_le_exp (by positivity) t1
  have p3E : (3:ℝ)^(k+2) ≤ Real.exp (2*t^4) := by
    have e3 : (3:ℝ) ≤ Real.exp 2 := by
      have := Real.add_one_le_exp (1:ℝ)
      have h2 : Real.exp 2 = Real.exp 1^2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h2]; nlinarith
    have h := pow_le_pow_left₀ (by norm_num) e3 (k+2)
    rw [← Real.exp_nat_mul] at h
    refine h.trans (Real.exp_le_exp.2 ?_)
    have := t_pow_le t1 (p:=1) (by norm_num); rw [pow_one] at this
    push_cast; rw [htd] at this ⊢; nlinarith
  have chE : Real.exp (chartExponent ν 1 (variationExponent ν 1)*(((k+2+1:ℕ):ℝ)+1)^2) ≤
      Real.exp (chartExponent ν 1 (variationExponent ν 1)*t^4) := by
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ ch0)
    have e : (((k+2+1:ℕ):ℝ)+1) = t := by push_cast; rw [htd]; ring
    rw [e]; exact t_pow_le t1 (by norm_num)
  set E0 := Real.exp (K0*t^4)
  have K0d : K0 = crossE ν+(2*forwardCost ν 1+8*budC ν)+driftCost ν 1+forceGapCost ν^2+forceGapCost ν+
    chartExponent ν 1 (variationExponent ν 1)+(1+1/ν)^2+10 := by simp only [K0]; unfold gqE; ring
  have up : ∀ {x a : ℝ},x ≤ K0 → a ≤ Real.exp (x*t^4) → a ≤ E0 := fun hx ha => exp_le_exp_of hx t1 ha
  -- the seven terms
  have T1 : crossCost194 ν (k+1)*(m*W) ≤ E0 :=
    up (by rw [K0d]; linarith [sq_nonneg (forceGapCost ν), sq_nonneg (1+1/ν)]) (mexp cr0 (mul_nonneg m0 W0) crE (mexp m0 W0 mE WE))
  have T2 : m^2*driftCost ν 1*W ≤ E0 :=
    up (by rw [K0d]; linarith [sq_nonneg (forceGapCost ν), sq_nonneg (1+1/ν)]) (mexp (by positivity) W0 (mexp (by positivity) (by linarith) m2E drE) WE)
  have T3 : m*3^(k+2)*forceGapCost ν^2*driftCost ν 1 ≤ E0 :=
    up (by rw [K0d]; linarith [sq_nonneg (forceGapCost ν), sq_nonneg (1+1/ν)]) (mexp (by positivity) (by linarith)
      (mexp (by positivity) (by positivity) (mexp m0 (by positivity) mE p3E) fg2E) drE)
  have T4 : m*W ≤ E0 := up (by rw [K0d]; linarith [sq_nonneg (forceGapCost ν), sq_nonneg (1+1/ν)]) (mexp m0 W0 mE WE)
  have T5 : Real.exp (chartExponent ν 1 (variationExponent ν 1)*(((k+2+1:ℕ):ℝ)+1)^2)*m^2*W ≤ E0 :=
    up (by rw [K0d]; linarith [sq_nonneg (forceGapCost ν), sq_nonneg (1+1/ν)]) (mexp (by positivity) W0 (mexp (by positivity) (by positivity) chE m2E) WE)
  have T6 : m^2*(1+1/ν)^2 ≤ E0 := up (by rw [K0d]; linarith [sq_nonneg (forceGapCost ν), sq_nonneg (1+1/ν)]) (mexp (by positivity) (by positivity) m2E nuE)
  have T7 : m*forceGapCost ν*driftCost ν 1 ≤ E0 :=
    up (by rw [K0d]; linarith [sq_nonneg (forceGapCost ν), sq_nonneg (1+1/ν)]) (mexp (by positivity) (by linarith) (mexp m0 g0 mE fgE) drE)
  have E00 : 0 ≤ E0 := (Real.exp_pos _).le
  have CL0 : 0 ≤ CL := by linarith
  -- multiply by `ρ` and `C_L`
  have T1' := mul_le_mul_of_nonneg_left T1 (show (0:ℝ) ≤ 2 by norm_num)
  have T4' := mul_le_mul_of_nonneg_left T4 CL0
  have T5' := mul_le_mul_of_nonneg_left T5 (show 0 ≤ 2*CL by positivity)
  have T6' := mul_le_mul_of_nonneg_left T6 (show 0 ≤ 6*ρ*CL by positivity)
  have T7' := mul_le_mul_of_nonneg_left T7 ρ0
  have q1 := mul_nonneg (mul_nonneg ρ0 CL0) E00
  have q2 := mul_le_mul_of_nonneg_right CL1 E00
  have q3 := mul_le_mul_of_nonneg_left CL1 (mul_nonneg ρ0 E00)
  have q4 := mul_nonneg CL0 E00
  have R1 : E0 ≤ (1+ρ)*CL*E0 := by linarith
  have RC : CL*E0 ≤ (1+ρ)*CL*E0 := by linarith
  have Rr : ρ*E0 ≤ (1+ρ)*CL*E0 := by linarith
  have Rrc : ρ*CL*E0 ≤ (1+ρ)*CL*E0 := by linarith
  have e4 : 28*((1+ρ)*CL*E0) ≤ (1+ρ)*CL*Real.exp (gqE ν*t^4) := by
    have h28 : (28:ℝ) ≤ Real.exp (4*t^4) := by
      refine le_trans ?_ (Real.exp_le_exp.2 (show (4:ℝ) ≤ 4*t^4 by linarith))
      have e2 : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
      have h4 : Real.exp 4 = Real.exp 1^4 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h4]
      have e25 : (2.7:ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have := pow_le_pow_left₀ (by norm_num) e25 4
      norm_num at this ⊢; linarith
    have : 28*E0 ≤ Real.exp (gqE ν*t^4) := by
      refine (mul_le_mul_of_nonneg_right h28 E00).trans (le_of_eq ?_)
      rw [exp_mul_exp]; congr 1; simp only [K0]; ring
    have R0 : 0 ≤ (1+ρ)*CL := by positivity
    have := mul_le_mul_of_nonneg_left this R0
    linarith
  simp only [Gq]
  rw [← hW,← hm]
  have eq : 2*(crossCost194 ν (k+1)*(2*m*W)+m^2*driftCost ν 1*W+m*3^(k+2)*forceGapCost ν^2*driftCost ν 1+
    m*W*CL+2*Real.exp (chartExponent ν 1 (variationExponent ν 1)*(((k+2+1:ℕ):ℝ)+1)^2)*m^2*CL*W+
    6*ρ*m^2*(1+1/ν)^2*CL+ρ*m*forceGapCost ν*driftCost ν 1) =
    2*(2*(crossCost194 ν (k+1)*(m*W))+m^2*driftCost ν 1*W+m*3^(k+2)*forceGapCost ν^2*driftCost ν 1+
    CL*(m*W)+2*CL*(Real.exp (chartExponent ν 1 (variationExponent ν 1)*(((k+2+1:ℕ):ℝ)+1)^2)*m^2*W)+
    6*ρ*CL*(m^2*(1+1/ν)^2)+ρ*(m*forceGapCost ν*driftCost ν 1)) := by ring
  rw [eq]
  linarith

include p in
theorem Gq_nonneg {ρ CL : ℝ} (ρ0 : 0 ≤ ρ) (CL0 : 0 ≤ CL) (k : ℕ) : 0 ≤ Gq ν ρ k CL := by
  have f1 := forward_cost_one (ν:=ν) (zero_le_one (α:=ℝ))
  have d1 := drift_cost_one (ν:=ν) (zero_le_one (α:=ℝ))
  have g0 := force_gap_cost_nonneg p
  have cr0 := cross_cost_pos194 ν (k+1)
  have f0 : 0 ≤ forwardCost ν 1 := by linarith
  have d0 : 0 ≤ driftCost ν 1 := by linarith
  have cm0 : 0 ≤ costM ν (k+3) := by unfold costM; positivity
  have W0 : 0 ≤ costM ν (k+3)*forwardCost ν 1^(k+3) := mul_nonneg cm0 (pow_nonneg f0 _)
  simp only [Gq]
  set W := costM ν (k+3)*forwardCost ν 1^(k+3)
  set m : ℝ := (k:ℝ)+3
  have m0 : 0 ≤ m := by positivity
  have a1 : 0 ≤ crossCost194 ν (k+1)*(2*m*W) := mul_nonneg cr0 (mul_nonneg (by positivity) W0)
  have a2 : 0 ≤ m^2*driftCost ν 1*W := mul_nonneg (mul_nonneg (by positivity) d0) W0
  have a3 : 0 ≤ m*3^(k+2)*forceGapCost ν^2*driftCost ν 1 := mul_nonneg (by positivity) d0
  have a4 : 0 ≤ m*W*CL := mul_nonneg (mul_nonneg m0 W0) CL0
  have a5 : 0 ≤ 2*Real.exp (chartExponent ν 1 (variationExponent ν 1)*(((k+2+1:ℕ):ℝ)+1)^2)*m^2*CL*W :=
    mul_nonneg (mul_nonneg (by positivity) CL0) W0
  have a6 : 0 ≤ 6*ρ*m^2*(1+1/ν)^2*CL := mul_nonneg (by positivity) CL0
  have a7 : 0 ≤ ρ*m*forceGapCost ν*driftCost ν 1 := mul_nonneg (mul_nonneg (by positivity) g0) d0
  linarith

theorem gqE_nonneg (p : 0<ν) : 0 ≤ gqE ν := by
  have f1 := forward_cost_one (ν:=ν) (zero_le_one (α:=ℝ))
  have d1 := drift_cost_one (ν:=ν) (zero_le_one (α:=ℝ))
  have g0 := force_gap_cost_nonneg p
  have b0 := budC_nonneg p
  have ch0 : 0 ≤ chartExponent ν 1 (variationExponent ν 1) := chartE_nonneg
  have gr0 : 0 ≤ gradeExponent ν 1 := gradeE_nonneg
  have cE0 : 0 ≤ crossE ν := by unfold crossE; positivity
  unfold gqE; positivity

/-- **`Gq` is a coarse factor** along slabs whose degree is `O(mStar n)` and whose `ρ` is coarse. -/
theorem coarse_Gq (nS kS : ℕ → ℕ) (ρS : ℕ → ℝ) (hn : Tendsto nS atTop atTop) {A CL : ℝ}
    (hk : ∀ᶠ j in atTop,(kS j:ℝ)+4 ≤ A*((mStar (nS j):ℝ)+1)) (hρ : Coarse nS ρS) (hρ0 : ∀ j,0 ≤ ρS j)
    (CL1 : 1 ≤ CL) (p : 0<ν) : Coarse nS (fun j => Gq ν (ρS j) (kS j) CL) := by
  have gE := gqE_nonneg p
  have hg : Coarse nS (fun j => (1+ρS j)*CL*Real.exp ((gqE ν*A^4)*((mStar (nS j):ℝ)+1)^4)) :=
    (((Coarse.const (nS:=nS) hn 1).add hn hρ).mul hn (Coarse.const hn CL)).mul hn
      (coarse_mStar_exp nS hn (by positivity))
  refine hg.mono ?_
  filter_upwards [hk] with j hj
  have G0 := Gq_nonneg (CL:=CL) p (hρ0 j) (by linarith) (kS j)
  have R0 : 0 ≤ (1+ρS j)*CL := by have := hρ0 j; positivity
  rw [abs_of_nonneg G0,abs_of_nonneg (by positivity)]
  refine (Gq_le_exp p (hρ0 j) CL1 (kS j)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) R0)
  have t0 : (0:ℝ) ≤ (kS j:ℝ)+4 := by positivity
  have h4 := pow_le_pow_left₀ t0 hj 4
  rw [mul_pow] at h4
  have := mul_le_mul_of_nonneg_left h4 gE
  linarith

end
end SlabHeat3D.EulerSum
