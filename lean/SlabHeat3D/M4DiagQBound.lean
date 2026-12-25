import SlabHeat3D.M4QDiagB
import SlabHeat3D.M4BudgetExp

/-!
# M4: the diagonal second-order error is a coarse factor times three small quantities

growing.tex, proof of le:gr-identities: "Up to errors that are negligible after multiplication
by the coarse factors". The error `ε²·diagQ` of `diag_qB` is bounded here by
`ε²·Gq·(√count·T+e^{-rate·r_b}X+εX)` (`diagQ_le`), where `Gq` collects the degree constants
(`cost194≤fc^N e^{C_b(2N+1)^3}`, `crossCost194`, `3^{k+2}`, the chart exponential, `ρ`, `C_L`),
`T` is the normalized reading-transfer bound, `X` the layer size, and the tail rate is taken at the
largest label count `2k+6` (`erate_mono`).
-/

namespace SlabHeat3D.EulerSum
open Finset
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {ν : ℝ} (p : 0<ν)

/-- The budget exponent constant of `budget194_le_exp`. -/
def budC (ν : ℝ) : ℝ := 100*(1+rankB ν+tail0 ν)

/-- Uniform bound of `cost194 ν j l` for `j,l≤N`. -/
def costM (ν : ℝ) (N : ℕ) : ℝ := forwardCost ν 1^N*Real.exp (budC ν*(2*(N:ℝ)+1)^3)

include p in
theorem budC_nonneg : 0 ≤ budC ν := by
  have := rankB_nonneg p; have := tail0_nonneg p; unfold budC; positivity

include p in
theorem cost194_le {j l N : ℕ} (hj : j ≤ N) (hl : l ≤ N) : cost194 ν j l ≤ costM ν N := by
  have f1 := forward_cost_one (ν:=ν) (zero_le_one (α:=ℝ))
  unfold cost194 costM
  refine mul_le_mul (pow_le_pow_right₀ f1 hj) ((budget194_le_exp p j l).trans
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ (budC_nonneg p)))) (budget_nonneg p) (by positivity)
  have : ((j+l:ℕ):ℝ)+1 ≤ 2*(N:ℝ)+1 := by
    have : j+l ≤ 2*N := by omega
    exact_mod_cast (by omega : j+l+1 ≤ 2*N+1)
  exact pow_le_pow_left₀ (by positivity) this 3
where budget_nonneg (p : 0<ν) : 0 ≤ budget194 ν j l :=
  sum_nonneg fun q _ => budget_pos194 p q

/-- The tail factor at `N` labels. -/
def erate (ν : ℝ) (N rb : ℕ) : ℝ := Real.exp (-rate194 ν N*rb)

include p in
theorem erate_mono {N N' : ℕ} (h : N ≤ N') (rb : ℕ) : erate ν N rb ≤ erate ν N' rb := by
  unfold erate
  refine Real.exp_le_exp.2 ?_
  have r0 : 0 < rate194 ν N' := rate_pos194 p N'
  have : rate194 ν N' ≤ rate194 ν N := by
    unfold rate194 rankRate
    have δ := slab_decay_pos p (zero_le_one (α:=ℝ))
    refine div_le_div_of_nonneg_left δ.le (by positivity) ?_
    have : ((2*(N+2):ℕ):ℝ) ≤ ((2*(N'+2):ℕ):ℝ) := by exact_mod_cast (by omega)
    exact pow_le_pow_left₀ (by positivity) this 2
  have rb0 : (0:ℝ) ≤ rb := Nat.cast_nonneg rb
  nlinarith

theorem one_le_count194 (rb : ℕ) : (1:ℝ) ≤ count194 rb := by
  unfold count194
  have : 0 < Fintype.card (↥(box192 rb) × Bool × Bool) := by
    refine Fintype.card_pos_iff.2 ⟨⟨⟨(0,0,0),?_⟩,true,true⟩⟩
    simp [box192]
  exact_mod_cast this

include p in
theorem mB194_le {j l rb N N' : ℕ} (hj : j ≤ N) (hl : l+1 ≤ N) (hN : j+(l+1) ≤ N') {T X : ℝ}
    (T0 : 0 ≤ T) (X0 : 0 ≤ X) :
    mB ν 1 j l rb T X ≤ costM ν N*forwardCost ν 1^N*(Real.sqrt (count194 rb)*T+erate ν N' rb*X) := by
  have f1 := forward_cost_one (ν:=ν) (zero_le_one (α:=ℝ))
  have c0 : 0 ≤ cost194 ν j (l+1) := cost_pos194 p
  have e0 : 0 ≤ erate ν N' rb := (Real.exp_pos _).le
  have p1 : forwardCost ν 1^(l+1-2) ≤ forwardCost ν 1^N := pow_le_pow_right₀ f1 (by omega)
  have p2 : forwardCost ν 1^(l+1) ≤ forwardCost ν 1^N := pow_le_pow_right₀ f1 hl
  have em := erate_mono p hN rb
  have s0 := Real.sqrt_nonneg (count194 rb)
  unfold mB
  rw [one_mul]
  refine (mul_le_mul_of_nonneg_right (cost194_le p hj hl) (by positivity)).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by unfold costM; positivity)
  have a1 : Real.sqrt (count194 rb)*(forwardCost ν 1^(l+1-2)*T) ≤ forwardCost ν 1^N*(Real.sqrt (count194 rb)*T) := by
    nlinarith [mul_le_mul_of_nonneg_right p1 (mul_nonneg s0 T0)]
  have a2 : Real.exp (-rate194 ν (j+(l+1))*rb)*(forwardCost ν 1^(l+1)*X) ≤ forwardCost ν 1^N*(erate ν N' rb*X) := by
    have : Real.exp (-rate194 ν (j+(l+1))*rb) = erate ν (j+(l+1)) rb := rfl
    rw [this]
    have q1 := mul_le_mul em p2 (by positivity) e0
    nlinarith [mul_le_mul_of_nonneg_right q1 X0]
  nlinarith

include p in
theorem sB194_le {j l rb N N' : ℕ} (hj : j ≤ N) (hl : l ≤ N) (hN : j+l ≤ N') {T X : ℝ}
    (T0 : 0 ≤ T) (X0 : 0 ≤ X) :
    sB' ν 1 j l rb T X ≤ costM ν N*forwardCost ν 1^N*(Real.sqrt (count194 rb)*T+erate ν N' rb*X) := by
  have f1 := forward_cost_one (ν:=ν) (zero_le_one (α:=ℝ))
  have c0 : 0 ≤ cost194 ν j l := cost_pos194 p
  have e0 : 0 ≤ erate ν N' rb := (Real.exp_pos _).le
  have p1 : forwardCost ν 1^(l-2) ≤ forwardCost ν 1^N := pow_le_pow_right₀ f1 (by omega)
  have p2 : forwardCost ν 1^l ≤ forwardCost ν 1^N := pow_le_pow_right₀ f1 hl
  have em := erate_mono p hN rb
  have s0 := Real.sqrt_nonneg (count194 rb)
  unfold sB'
  rw [one_mul]
  refine (mul_le_mul_of_nonneg_right (cost194_le p hj hl) (by positivity)).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by unfold costM; positivity)
  have a1 : Real.sqrt (count194 rb)*(forwardCost ν 1^(l-2)*T) ≤ forwardCost ν 1^N*(Real.sqrt (count194 rb)*T) := by
    nlinarith [mul_le_mul_of_nonneg_right p1 (mul_nonneg s0 T0)]
  have a2 : Real.exp (-rate194 ν (j+l)*rb)*(forwardCost ν 1^l*X) ≤ forwardCost ν 1^N*(erate ν N' rb*X) := by
    have : Real.exp (-rate194 ν (j+l)*rb) = erate ν (j+l) rb := rfl
    rw [this]
    have q1 := mul_le_mul em p2 (by positivity) e0
    nlinarith [mul_le_mul_of_nonneg_right q1 X0]
  nlinarith

/-- The coarse factor of the diagonal second-order error at degree `k+3`. -/
def Gq (ν ρ : ℝ) (k : ℕ) (CL : ℝ) : ℝ :=
  let W := costM ν (k+3)*forwardCost ν 1^(k+3)
  let m : ℝ := (k:ℝ)+3
  2*(crossCost194 ν (k+1)*(2*m*W)+m^2*driftCost ν 1*W+m*3^(k+2)*forceGapCost ν^2*driftCost ν 1+
    m*W*CL+2*Real.exp (chartExponent ν 1 (variationExponent ν 1)*(((k+2+1:ℕ):ℝ)+1)^2)*m^2*CL*W+
    6*ρ*m^2*(1+1/ν)^2*CL+ρ*m*forceGapCost ν*driftCost ν 1)

include p in
/-- **The diagonal second-order error is `Gq·(√count·T+e^{-rate·r_b}X+εX)`.** -/
theorem diagQ_le {ε ρ : ℝ} (e0 : 0 ≤ ε) (e1 : ε ≤ 1) (ρ0 : 0 ≤ ρ) (k rb : ℕ) {T X CL : ℝ}
    (T0 : 0 ≤ T) (X0 : 0 ≤ X) (CL1 : 1 ≤ CL) :
    diagQ ν ε ρ k rb T X CL ≤
      Gq ν ρ k CL*(Real.sqrt (count194 rb)*T+erate ν (2*k+6) rb*X+ε*X) := by
  set W := costM ν (k+3)*forwardCost ν 1^(k+3) with hW
  set m : ℝ := (k:ℝ)+3 with hm
  set A := Real.sqrt (count194 rb)*T+erate ν (2*k+6) rb*X with hA
  set B := A+ε*X with hB
  have f1 := forward_cost_one (ν:=ν) (zero_le_one (α:=ℝ))
  have d1 := drift_cost_one (ν:=ν) (zero_le_one (α:=ℝ))
  have g0 := force_gap_cost_nonneg p
  have W0 : 0 ≤ W := by rw [hW]; unfold costM; positivity
  have s1 : 1 ≤ Real.sqrt (count194 rb) := Real.one_le_sqrt.2 (one_le_count194 rb)
  have er0 : 0 ≤ erate ν (2*k+6) rb := (Real.exp_pos _).le
  have A0 : 0 ≤ A := by rw [hA]; positivity
  have AB : A ≤ B := by rw [hB]; have := mul_nonneg e0 X0; linarith
  have TA : T ≤ A := by rw [hA]; nlinarith [mul_le_mul_of_nonneg_right s1 T0, mul_nonneg er0 X0]
  have XB : ε*X ≤ B := by rw [hB]; linarith
  have cc0 := cross_cost_pos194 ν (k+1)
  have m0 : (0:ℝ) ≤ m := by rw [hm]; positivity
  -- the two sums
  have sm : ∑ j : Fin (k+3),mB ν 1 j (k+2) rb T X ≤ m*(W*A) := by
    refine (sum_le_sum fun j _ => (mB194_le p (N:=k+3) (N':=2*k+6) (by omega) (by omega) (by omega) T0 X0)).trans
      (le_of_eq ?_)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,hm,hW,hA]; push_cast; ring
  have ss : ∑ j : Fin (k+2),sB' ν 1 j (k+2) rb T X ≤ m*(W*A) := by
    refine (sum_le_sum fun j _ => (sB194_le p (N:=k+3) (N':=2*k+6) (by omega) (by omega) (by omega) T0 X0)).trans ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← hW,← hA]
    have : ((k+2:ℕ):ℝ) ≤ m := by rw [hm]; push_cast; linarith
    exact mul_le_mul_of_nonneg_right this (mul_nonneg W0 A0)
  -- the remaining cost194 terms
  have c2 : cost194 ν (k+2) (k+2)*(Real.sqrt (count194 rb)*(forwardCost ν 1^(k+2-2)*T)+
      Real.exp (-rate194 ν (k+2+(k+2))*rb)*(forwardCost ν 1^(k+2)*X)) ≤ W*A := by
    have h := sB194_le p (j:=k+2) (l:=k+2) (rb:=rb) (N:=k+3) (N':=2*k+6) (by omega) (by omega) (by omega) T0 X0
    unfold sB' at h; rw [one_mul] at h; rw [hW,hA]; exact h
  have c3 : cost194 ν (k+3) (k+2+1)*(Real.sqrt (count194 rb)*(forwardCost ν 1^(k+2+1-2)*(CL*T))+
      Real.exp (-rate194 ν (k+3+(k+2+1))*rb)*(forwardCost ν 1^(k+2+1)*(CL*X))) ≤ CL*(W*A) := by
    have h := sB194_le p (j:=k+3) (l:=k+2+1) (rb:=rb) (N:=k+3) (N':=2*k+6) (by omega) (by omega) (by omega) T0 X0
    unfold sB' at h; rw [one_mul] at h
    have e : cost194 ν (k+3) (k+2+1)*(Real.sqrt (count194 rb)*(forwardCost ν 1^(k+2+1-2)*(CL*T))+
      Real.exp (-rate194 ν (k+3+(k+2+1))*rb)*(forwardCost ν 1^(k+2+1)*(CL*X))) =
      CL*(cost194 ν (k+3) (k+2+1)*(Real.sqrt (count194 rb)*(forwardCost ν 1^(k+2+1-2)*T)+
      Real.exp (-rate194 ν (k+3+(k+2+1))*rb)*(forwardCost ν 1^(k+2+1)*X))) := by ring
    rw [e,hW,hA]; exact mul_le_mul_of_nonneg_left h (by linarith)
  have sm5 : ∑ j : Fin (k+3),((k+2:ℕ)+1)*(CL*mB ν 1 j (k+2) rb T X) ≤ m*(CL*(m*(W*A))) := by
    rw [← mul_sum,← mul_sum]
    have : (((k+2:ℕ):ℝ)+1) = m := by rw [hm]; push_cast; ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left sm (by linarith)) m0
  -- assemble
  have k3 : (((k+3:ℕ):ℝ)) = m := by rw [hm]; push_cast; ring
  have k3' : (((k+2+1:ℕ):ℝ)) = m := by rw [hm]; push_cast; ring
  have ch0 : 0 ≤ Real.exp (chartExponent ν 1 (variationExponent ν 1)*(((k+2+1:ℕ):ℝ)+1)^2) := (Real.exp_pos _).le
  have t1 := mul_le_mul_of_nonneg_left (add_le_add sm ss) cc0
  have t2 := mul_le_mul_of_nonneg_left c2 (show 0 ≤ m^2*driftCost ν 1 by positivity)
  have t3 : m*(3^(k+2)*(forceGapCost ν^2*ε^2)*(driftCost ν 1*X)) ≤ m*3^(k+2)*forceGapCost ν^2*driftCost ν 1*B := by
    have : ε^2*X ≤ B := le_trans (by have := mul_le_mul_of_nonneg_right e1 (mul_nonneg e0 X0); linarith) XB
    have h := mul_le_mul_of_nonneg_left this (show 0 ≤ m*3^(k+2)*forceGapCost ν^2*driftCost ν 1 by positivity)
    linarith
  have t4 := mul_le_mul_of_nonneg_left c3 m0
  have t5 := mul_le_mul_of_nonneg_left sm5 (show 0 ≤ 2*Real.exp (chartExponent ν 1 (variationExponent ν 1)*(((k+2+1:ℕ):ℝ)+1)^2) by positivity)
  have t6 : 3*(ρ*(m^2*((1+1/ν)^2*(2*(CL*T))))) ≤ 6*ρ*m^2*(1+1/ν)^2*CL*B := by
    have h := mul_le_mul_of_nonneg_left (TA.trans AB) (show 0 ≤ 6*ρ*m^2*(1+1/ν)^2*CL by
      have : 0 ≤ CL := by linarith
      positivity)
    linarith
  have t7 : ε*ρ*(m*forceGapCost ν*driftCost ν 1*X) ≤ ρ*m*forceGapCost ν*driftCost ν 1*B := by
    have h := mul_le_mul_of_nonneg_left XB (show 0 ≤ ρ*m*forceGapCost ν*driftCost ν 1 by positivity)
    linarith
  have WA : W*A ≤ W*B := mul_le_mul_of_nonneg_left AB W0
  have CL0 : 0 ≤ CL := by linarith
  unfold diagQ Gq
  simp only [k3] at *
  rw [← hW,← hm]
  have u1 : crossCost194 ν (k+1)*(m*(W*A)+m*(W*A)) ≤ crossCost194 ν (k+1)*(2*m*W)*B := by
    have := mul_le_mul_of_nonneg_left WA (show 0 ≤ crossCost194 ν (k+1)*(2*m) by positivity)
    linarith
  have u2 : m^2*driftCost ν 1*(W*A) ≤ m^2*driftCost ν 1*W*B := by
    have := mul_le_mul_of_nonneg_left WA (show 0 ≤ m^2*driftCost ν 1 by positivity); linarith
  have u4 : m*(CL*(W*A)) ≤ m*W*CL*B := by
    have := mul_le_mul_of_nonneg_left WA (show 0 ≤ m*CL by positivity); linarith
  have u5 : 2*Real.exp (chartExponent ν 1 (variationExponent ν 1)*(m+1)^2)*(m*(CL*(m*(W*A)))) ≤
      2*Real.exp (chartExponent ν 1 (variationExponent ν 1)*(m+1)^2)*m^2*CL*W*B := by
    have := mul_le_mul_of_nonneg_left WA (show 0 ≤ 2*Real.exp (chartExponent ν 1 (variationExponent ν 1)*(m+1)^2)*m^2*CL by positivity)
    linarith
  linarith [t1,t2,t3,t4,t5,t6,t7,u1,u2,u4,u5]

end
end SlabHeat3D.EulerSum
