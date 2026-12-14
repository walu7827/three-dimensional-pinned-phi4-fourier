import SlabHeat3D.SpecAngle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Real.Pi.Bounds

/-! # M3, Lemma st-spec: the end phase and the counting of frequencies

Paper (proof of Lemma st-spec). With
`φ(θ)=arctan(εb_c(θ)/(2sin(θ/2)-εb_s(θ)))`: "The denominator is comparable
to `θ`, `φ(0+)=π/2` and `φ(π-)=0`. Near the low end `b_c` is bounded below,
so `|φ'| ≤ C/ε`; elsewhere `φ'=O(ε)` … `N θ-2φ(θ)=jπ` … The left side is
strictly increasing with derivative comparable to `N` and limits `-π` and
`Nπ`, which gives exactly `N` distinct frequencies and the statements on
`θ_j`."

This file is the real analysis of that step, for any `b_c`, `b_s` with the
properties proved in `SpecAngle`: bounded, Lipschitz, `b_c(0) ≥ c₀>0`,
`b_s(0)=0`, `b_c(π)=0`. Derivative bounds are used in Lipschitz form.
-/

namespace SlabHeat3D
open Real Set Matrix

noncomputable section

theorem arctan_lip (x y : ℝ) : |arctan x-arctan y| ≤ |x-y| := by
  have h : LipschitzWith 1 arctan := lipschitzWith_of_nnnorm_deriv_le differentiable_arctan fun x => by
    have : deriv arctan x=1/(1+x^2) := by rw [Real.deriv_arctan]
    rw [this,← NNReal.coe_le_coe,coe_nnnorm,Real.norm_eq_abs,abs_of_pos (by positivity),NNReal.coe_one]
    rw [div_le_one (by positivity)]; nlinarith [sq_nonneg x]
  simpa [edist_dist] using h x y

theorem arctan_abs_le (x : ℝ) : |arctan x| ≤ |x| := by
  simpa using arctan_lip x 0

/-- The properties of the end coefficients used in the counting. -/
structure PhaseHyp (ε B L c0 : ℝ) (bc bs : ℝ → ℝ) : Prop where
  ε_pos : 0<ε
  ε_le : ε ≤ 1
  L_nonneg : 0 ≤ L
  B_nonneg : 0 ≤ B
  c0_pos : 0<c0
  bc_bd : ∀ θ,|bc θ| ≤ B
  bs_bd : ∀ θ,|bs θ| ≤ B
  bc_lip : ∀ θ θ',|bc θ-bc θ'| ≤ L*|θ-θ'|
  bs_lip : ∀ θ θ',|bs θ-bs θ'| ≤ L*|θ-θ'|
  bc_zero : c0 ≤ bc 0
  bs_zero : bs 0=0
  bc_pi : bc π=0
  small : ε*L ≤ 1/8

/-- `2sin(θ/2)-εb_s(θ)`. -/
def dEnd (ε : ℝ) (bs : ℝ → ℝ) (θ : ℝ) : ℝ := 2*sin (θ/2)-ε*bs θ
/-- The end phase `φ(θ)`. -/
def phase (ε : ℝ) (bc bs : ℝ → ℝ) (θ : ℝ) : ℝ := arctan (ε*bc θ/dEnd ε bs θ)
/-- `Nθ-2φ(θ)`. -/
def phaseF (N : ℕ) (ε : ℝ) (bc bs : ℝ → ℝ) (θ : ℝ) : ℝ := (N:ℝ)*θ-2*phase ε bc bs θ
/-- The end of the low region, where `b_c ≥ c₀/2`. -/
def theta1 (c0 L : ℝ) : ℝ := min (π/2) (c0/(2*(L+1)))
def phaseQ (B L : ℝ) : ℝ := 2*B+(2+B)*L
/-- The Lipschitz constant of `εφ`. -/
def phaseM (c0 B L : ℝ) : ℝ := 4*phaseQ B L/c0^2+4*phaseQ B L/theta1 c0 L^2

variable {ε B L c0 : ℝ} {bc bs : ℝ → ℝ}

theorem PhaseHyp.theta1_pos (h : PhaseHyp ε B L c0 bc bs) : 0<theta1 c0 L := by
  unfold theta1
  have := h.c0_pos; have := h.L_nonneg
  exact lt_min (by positivity) (by positivity)

theorem theta1_le (c0 L : ℝ) : theta1 c0 L ≤ π/2 := min_le_left _ _

theorem PhaseHyp.Q_nonneg (h : PhaseHyp ε B L c0 bc bs) : 0 ≤ phaseQ B L := by
  unfold phaseQ; have := h.B_nonneg; have := h.L_nonneg; positivity

theorem PhaseHyp.M_nonneg (h : PhaseHyp ε B L c0 bc bs) : 0 ≤ phaseM c0 B L := by
  unfold phaseM; have := h.Q_nonneg; have := h.theta1_pos; have := h.c0_pos; positivity

theorem PhaseHyp.bs_le (h : PhaseHyp ε B L c0 bc bs) {θ : ℝ} (h0 : 0 ≤ θ) : |ε*bs θ| ≤ θ/8 := by
  have b := h.bs_lip θ 0
  rw [h.bs_zero,sub_zero,sub_zero,abs_of_nonneg h0] at b
  rw [abs_mul,abs_of_pos h.ε_pos]
  calc ε*|bs θ| ≤ ε*(L*θ) := by gcongr; exact h.ε_pos.le
    _ = (ε*L)*θ := by ring
    _ ≤ 1/8*θ := mul_le_mul_of_nonneg_right h.small h0
    _ = θ/8 := by ring

theorem PhaseHyp.dEnd_ge (h : PhaseHyp ε B L c0 bc bs) {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π) :
    θ/2 ≤ dEnd ε bs θ := by
  have s1 : 2/π*(θ/2) ≤ sin (θ/2) := mul_le_sin (by linarith) (by linarith)
  have e : 2/π*(θ/2)=θ/π := by field_simp
  have p : 5/16*θ ≤ θ/π := by
    rw [le_div_iff₀ pi_pos]; nlinarith [pi_lt_d2]
  have b := h.bs_le h0
  have := le_abs_self (ε*bs θ)
  unfold dEnd; linarith

theorem PhaseHyp.dEnd_le (h : PhaseHyp ε B L c0 bc bs) {θ : ℝ} (h0 : 0 ≤ θ) : dEnd ε bs θ ≤ 2*θ := by
  have s1 := sin_le (show 0 ≤ θ/2 by linarith)
  have b := h.bs_le h0
  have := neg_abs_le (ε*bs θ)
  unfold dEnd; linarith

theorem PhaseHyp.dEnd_abs (h : PhaseHyp ε B L c0 bc bs) (θ : ℝ) : |dEnd ε bs θ| ≤ 2+B := by
  unfold dEnd
  have a := abs_sin_le_one (θ/2)
  have b : |ε*bs θ| ≤ B := by
    rw [abs_mul,abs_of_pos h.ε_pos]
    calc ε*|bs θ| ≤ 1*B := mul_le_mul h.ε_le (h.bs_bd θ) (abs_nonneg _) zero_le_one
      _ = B := one_mul B
  calc |2*sin (θ/2)-ε*bs θ| ≤ |2*sin (θ/2)|+|ε*bs θ| := abs_sub _ _
    _ ≤ 2+B := by rw [abs_mul,abs_two]; linarith

theorem PhaseHyp.dEnd_lip (h : PhaseHyp ε B L c0 bc bs) (θ θ' : ℝ) :
    |dEnd ε bs θ-dEnd ε bs θ'| ≤ 2*|θ-θ'| := by
  unfold dEnd
  have a := abs_sin_sub_sin_le (θ/2) (θ'/2)
  rw [show θ/2-θ'/2=(θ-θ')/2 by ring,abs_div,abs_two] at a
  have b : |ε*bs θ-ε*bs θ'| ≤ |θ-θ'| := by
    rw [← mul_sub,abs_mul,abs_of_pos h.ε_pos]
    calc ε*|bs θ-bs θ'| ≤ ε*(L*|θ-θ'|) := by gcongr; exact h.ε_pos.le; exact h.bs_lip θ θ'
      _ = (ε*L)*|θ-θ'| := by ring
      _ ≤ 1*|θ-θ'| := mul_le_mul_of_nonneg_right (by linarith [h.small]) (abs_nonneg _)
      _ = |θ-θ'| := one_mul _
  calc |2*sin (θ/2)-ε*bs θ-(2*sin (θ'/2)-ε*bs θ')|
      = |2*(sin (θ/2)-sin (θ'/2))-(ε*bs θ-ε*bs θ')| := by ring_nf
    _ ≤ |2*(sin (θ/2)-sin (θ'/2))|+|ε*bs θ-ε*bs θ'| := abs_sub _ _
    _ ≤ 2*(|θ-θ'|/2)+|θ-θ'| := by rw [abs_mul,abs_two]; gcongr
    _ = 2*|θ-θ'| := by ring

theorem PhaseHyp.bc_low (h : PhaseHyp ε B L c0 bc bs) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ theta1 c0 L) :
    c0/2 ≤ bc θ := by
  have b := h.bc_lip θ 0
  rw [sub_zero,abs_of_nonneg h0] at b
  have := neg_abs_le (bc θ-bc 0)
  have hL := h.L_nonneg
  have t : θ ≤ c0/(2*(L+1)) := h1.trans (min_le_right _ _)
  have : L*θ ≤ c0/2 := by
    have : (L+1)*θ ≤ c0/2 := by
      rw [le_div_iff₀ (by positivity : (0:ℝ)<2*(L+1))] at t; linarith
    nlinarith
  have := h.bc_zero
  linarith

theorem div_sub_div_le {a b a' b' m A Bb : ℝ} (hm : 0<m) (hb : m ≤ b) (hb' : m ≤ b')
    (ha' : |a'| ≤ A) (hBb : |b'| ≤ Bb) :
    |a/b-a'/b'| ≤ (|a-a'| *Bb+A*|b-b'|)/m^2 := by
  have b0 : 0<b := lt_of_lt_of_le hm hb
  have b0' : 0<b' := lt_of_lt_of_le hm hb'
  have e : a/b-a'/b'=((a-a')*b'-a'*(b-b'))/(b*b') := by field_simp; ring
  have num : |(a-a')*b'-a'*(b-b')| ≤ |a-a'| *Bb+A*|b-b'| := by
    calc |(a-a')*b'-a'*(b-b')| ≤ |(a-a')*b'|+|a'*(b-b')| := abs_sub _ _
      _ = |a-a'| *|b'|+|a'| *|b-b'| := by rw [abs_mul,abs_mul]
      _ ≤ |a-a'| *Bb+A*|b-b'| := by gcongr
  have n0 : 0 ≤ |a-a'| *Bb+A*|b-b'| := (abs_nonneg _).trans num
  rw [e,abs_div,abs_of_pos (mul_pos b0 b0')]
  calc |(a-a')*b'-a'*(b-b')|/(b*b') ≤ (|a-a'| *Bb+A*|b-b'|)/(b*b') :=
        div_le_div_of_nonneg_right num (mul_pos b0 b0').le
    _ ≤ (|a-a'| *Bb+A*|b-b'|)/m^2 := by
        apply div_le_div_of_nonneg_left n0 (by positivity)
        nlinarith

theorem PhaseHyp.phase_low_eq (h : PhaseHyp ε B L c0 bc bs) {θ : ℝ} (h0 : 0<θ) (h1 : θ ≤ theta1 c0 L) :
    phase ε bc bs θ=π/2-arctan (dEnd ε bs θ/(ε*bc θ)) := by
  have hπ : θ ≤ π := h1.trans ((theta1_le c0 L).trans (by linarith [pi_pos]))
  have d0 : 0<dEnd ε bs θ := lt_of_lt_of_le (by linarith) (h.dEnd_ge h0.le hπ)
  have c : 0<bc θ := lt_of_lt_of_le (by linarith [h.c0_pos]) (h.bc_low h0.le h1)
  have g : 0<ε*bc θ/dEnd ε bs θ := div_pos (mul_pos h.ε_pos c) d0
  have := arctan_inv_of_pos g
  rw [inv_div] at this
  unfold phase; linarith

theorem PhaseHyp.phase_lip_low (h : PhaseHyp ε B L c0 bc bs) {θ θ' : ℝ} (h0 : 0<θ) (h1 : θ ≤ theta1 c0 L)
    (h0' : 0<θ') (h1' : θ' ≤ theta1 c0 L) :
    |phase ε bc bs θ-phase ε bc bs θ'| ≤ 4*phaseQ B L/c0^2/ε*|θ-θ'| := by
  rw [h.phase_low_eq h0 h1,h.phase_low_eq h0' h1']
  rw [show π/2-arctan (dEnd ε bs θ/(ε*bc θ))-(π/2-arctan (dEnd ε bs θ'/(ε*bc θ')))=
    -(arctan (dEnd ε bs θ/(ε*bc θ))-arctan (dEnd ε bs θ'/(ε*bc θ'))) by ring,abs_neg]
  refine (arctan_lip _ _).trans ?_
  have hε := h.ε_pos
  have e : dEnd ε bs θ/(ε*bc θ)-dEnd ε bs θ'/(ε*bc θ')=
      (1/ε)*(dEnd ε bs θ/bc θ-dEnd ε bs θ'/bc θ') := by field_simp
  rw [e,abs_mul,abs_of_pos (by positivity : (0:ℝ)<1/ε)]
  have q := div_sub_div_le (a:=dEnd ε bs θ) (a':=dEnd ε bs θ') (m:=c0/2) (A:=2+B) (Bb:=B)
    (by linarith [h.c0_pos]) (h.bc_low h0.le h1) (h.bc_low h0'.le h1') (h.dEnd_abs θ') (h.bc_bd θ')
  have n : |dEnd ε bs θ-dEnd ε bs θ'| *B+(2+B)*|bc θ-bc θ'| ≤ phaseQ B L*|θ-θ'| := by
    have := h.dEnd_lip θ θ'; have := h.bc_lip θ θ'; have := h.B_nonneg
    unfold phaseQ; nlinarith [abs_nonneg (θ-θ')]
  have hc0 := h.c0_pos
  calc 1/ε*|dEnd ε bs θ/bc θ-dEnd ε bs θ'/bc θ'| ≤ 1/ε*((phaseQ B L*|θ-θ'|)/(c0/2)^2) := by
        gcongr; exact q.trans (div_le_div_of_nonneg_right n (by positivity : (0:ℝ) ≤ (c0/2)^2))
    _ = 4*phaseQ B L/c0^2/ε*|θ-θ'| := by field_simp; ring

theorem PhaseHyp.phase_lip_high (h : PhaseHyp ε B L c0 bc bs) {θ θ' : ℝ} (h1 : theta1 c0 L ≤ θ) (hπ : θ ≤ π)
    (h1' : theta1 c0 L ≤ θ') (hπ' : θ' ≤ π) :
    |phase ε bc bs θ-phase ε bc bs θ'| ≤ ε*(4*phaseQ B L/theta1 c0 L^2)*|θ-θ'| := by
  unfold phase
  refine (arctan_lip _ _).trans ?_
  have t1 := h.theta1_pos
  have hε := h.ε_pos
  have dg : theta1 c0 L/2 ≤ dEnd ε bs θ := le_trans (by linarith) (h.dEnd_ge (by linarith) hπ)
  have dg' : theta1 c0 L/2 ≤ dEnd ε bs θ' := le_trans (by linarith) (h.dEnd_ge (by linarith) hπ')
  rw [mul_div_assoc,mul_div_assoc,← mul_sub,abs_mul,abs_of_pos hε]
  have q := div_sub_div_le (a:=bc θ) (a':=bc θ') (m:=theta1 c0 L/2) (A:=B) (Bb:=2+B)
    (by linarith) dg dg' (h.bc_bd θ') (h.dEnd_abs θ')
  have n : |bc θ-bc θ'| *(2+B)+B*|dEnd ε bs θ-dEnd ε bs θ'| ≤ phaseQ B L*|θ-θ'| := by
    have := h.dEnd_lip θ θ'; have := h.bc_lip θ θ'; have := h.B_nonneg
    unfold phaseQ; nlinarith [abs_nonneg (θ-θ')]
  calc ε*|bc θ/dEnd ε bs θ-bc θ'/dEnd ε bs θ'| ≤ ε*((phaseQ B L*|θ-θ'|)/(theta1 c0 L/2)^2) := by
        gcongr; exact q.trans (div_le_div_of_nonneg_right n (by positivity : (0:ℝ) ≤ (theta1 c0 L/2)^2))
    _ = ε*(4*phaseQ B L/theta1 c0 L^2)*|θ-θ'| := by field_simp; ring

theorem PhaseHyp.phase_lip_le (h : PhaseHyp ε B L c0 bc bs) {θ θ' : ℝ} (h0 : 0<θ) (hθ : θ ≤ θ') (hπ : θ' ≤ π) :
    |phase ε bc bs θ-phase ε bc bs θ'| ≤ phaseM c0 B L/ε*|θ-θ'| := by
  have hε := h.ε_pos
  have Q := h.Q_nonneg
  have t1 := h.theta1_pos
  have MA : 0 ≤ 4*phaseQ B L/c0^2/ε := by have := h.c0_pos; positivity
  have MB : 0 ≤ 4*phaseQ B L/theta1 c0 L^2 := by positivity
  have εMB : ε*(4*phaseQ B L/theta1 c0 L^2) ≤ 4*phaseQ B L/theta1 c0 L^2/ε := by
    rw [le_div_iff₀ hε]
    have e1 : ε*ε ≤ 1 := by nlinarith [h.ε_le]
    have := mul_le_mul_of_nonneg_right e1 MB
    linarith [show ε*(4*phaseQ B L/theta1 c0 L^2)*ε=ε*ε*(4*phaseQ B L/theta1 c0 L^2) by ring]
  have split : phaseM c0 B L/ε=4*phaseQ B L/c0^2/ε+4*phaseQ B L/theta1 c0 L^2/ε := by
    unfold phaseM; ring
  rw [split]
  have a0 : 0 ≤ |θ-θ'| := abs_nonneg _
  by_cases c1 : θ' ≤ theta1 c0 L
  · have := h.phase_lip_low h0 (hθ.trans c1) (h0.trans_le hθ) c1
    rw [add_mul]; linarith [mul_nonneg (div_nonneg MB hε.le) a0]
  · by_cases c2 : theta1 c0 L ≤ θ
    · have := h.phase_lip_high c2 (hθ.trans hπ) (c2.trans hθ) hπ
      have := mul_le_mul_of_nonneg_right εMB a0
      rw [add_mul]; linarith [mul_nonneg MA a0]
    · push Not at c1 c2
      have l := h.phase_lip_low h0 c2.le t1 le_rfl
      have r := h.phase_lip_high le_rfl ((theta1_le c0 L).trans (by linarith [pi_pos])) c1.le hπ
      have e1 : |θ-theta1 c0 L|=theta1 c0 L-θ := by rw [abs_sub_comm,abs_of_nonneg (by linarith)]
      have e2 : |theta1 c0 L-θ'|=θ'-theta1 c0 L := by rw [abs_sub_comm,abs_of_nonneg (by linarith)]
      have e3 : |θ-θ'|=θ'-θ := by rw [abs_sub_comm,abs_of_nonneg (by linarith)]
      rw [e1] at l; rw [e2] at r; rw [e3]
      have tri : |phase ε bc bs θ-phase ε bc bs θ'| ≤
          |phase ε bc bs θ-phase ε bc bs (theta1 c0 L)|+|phase ε bc bs (theta1 c0 L)-phase ε bc bs θ'| :=
        abs_sub_le _ _ _
      have r' : ε*(4*phaseQ B L/theta1 c0 L^2)*(θ'-theta1 c0 L) ≤
          4*phaseQ B L/theta1 c0 L^2/ε*(θ'-theta1 c0 L) := mul_le_mul_of_nonneg_right εMB (by linarith)
      have m1 := mul_le_mul_of_nonneg_left (by linarith : theta1 c0 L-θ ≤ θ'-θ) MA
      have m2 := mul_le_mul_of_nonneg_left (by linarith : θ'-theta1 c0 L ≤ θ'-θ) (div_nonneg MB hε.le)
      rw [add_mul]; linarith

theorem PhaseHyp.phase_lip (h : PhaseHyp ε B L c0 bc bs) {θ θ' : ℝ} (h0 : 0<θ) (hπ : θ ≤ π)
    (h0' : 0<θ') (hπ' : θ' ≤ π) :
    |phase ε bc bs θ-phase ε bc bs θ'| ≤ phaseM c0 B L/ε*|θ-θ'| := by
  rcases le_total θ θ' with c|c
  · exact h.phase_lip_le h0 c hπ'
  · rw [abs_sub_comm,abs_sub_comm θ]; exact h.phase_lip_le h0' c hπ

/-- **Slope of `Nθ-2φ(θ)`.** -/
theorem PhaseHyp.phaseF_slope (h : PhaseHyp ε B L c0 bc bs) {N : ℕ} (hN : 4*phaseM c0 B L/ε ≤ N)
    {θ θ' : ℝ} (h0 : 0<θ) (hθ : θ ≤ θ') (hπ : θ' ≤ π) :
    (N:ℝ)/2*(θ'-θ) ≤ phaseF N ε bc bs θ'-phaseF N ε bc bs θ ∧
      phaseF N ε bc bs θ'-phaseF N ε bc bs θ ≤ 3*(N:ℝ)/2*(θ'-θ) := by
  have l := h.phase_lip h0 (hθ.trans hπ) (h0.trans_le hθ) hπ
  rw [abs_sub_comm θ,abs_of_nonneg (by linarith : 0 ≤ θ'-θ)] at l
  have hε := h.ε_pos
  have M4 : phaseM c0 B L/ε ≤ N/4 := by
    rw [div_le_iff₀ hε]; rw [div_le_iff₀ hε] at hN; linarith
  have d := abs_le.mp l
  have : phaseM c0 B L/ε*(θ'-θ) ≤ N/4*(θ'-θ) := mul_le_mul_of_nonneg_right M4 (by linarith)
  unfold phaseF
  constructor <;> nlinarith [d.1,d.2]

theorem phase_abs_lt (ε : ℝ) (bc bs : ℝ → ℝ) (θ : ℝ) : |phase ε bc bs θ| < π/2 := by
  unfold phase
  rw [abs_lt]; exact ⟨neg_pi_div_two_lt_arctan _,arctan_lt_pi_div_two _⟩

theorem PhaseHyp.phase_low_ge (h : PhaseHyp ε B L c0 bc bs) {θ : ℝ} (h0 : 0<θ) (h1 : θ ≤ theta1 c0 L) :
    π/2-4*θ/(ε*c0) ≤ phase ε bc bs θ := by
  rw [h.phase_low_eq h0 h1]
  have hπ : θ ≤ π := h1.trans ((theta1_le c0 L).trans (by linarith [pi_pos]))
  have d0 : 0 ≤ dEnd ε bs θ := le_trans (by linarith) (h.dEnd_ge h0.le hπ)
  have c := h.bc_low h0.le h1
  have hc0 := h.c0_pos
  have hε := h.ε_pos
  have x0 : 0 ≤ dEnd ε bs θ/(ε*bc θ) := div_nonneg d0 (by nlinarith)
  have a := arctan_abs_le (dEnd ε bs θ/(ε*bc θ))
  rw [abs_of_nonneg x0] at a
  have b : dEnd ε bs θ/(ε*bc θ) ≤ 4*θ/(ε*c0) := by
    have bc0 : 0<bc θ := by linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have dl := h.dEnd_le h0.le
    have p1 := mul_le_mul_of_nonneg_right dl (by positivity : (0:ℝ) ≤ ε*c0)
    have p2 : θ*(ε*c0) ≤ θ*(ε*(2*bc θ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hε.le) h0.le
    nlinarith
  linarith [le_abs_self (arctan (dEnd ε bs θ/(ε*bc θ)))]

theorem PhaseHyp.phase_high_abs (h : PhaseHyp ε B L c0 bc bs) {θ : ℝ} (h1 : π/2 ≤ θ) (h2 : θ ≤ π) :
    |phase ε bc bs θ| ≤ 4*ε*L/π*(π-θ) := by
  unfold phase
  refine (arctan_abs_le _).trans ?_
  have d := h.dEnd_ge (by linarith [pi_pos]) h2
  have b := h.bc_lip θ π
  rw [h.bc_pi,sub_zero,abs_sub_comm,abs_of_nonneg (by linarith : 0 ≤ π-θ)] at b
  have hε := h.ε_pos
  rw [abs_div,abs_mul,abs_of_pos hε,abs_of_pos (by linarith [pi_pos] : 0<dEnd ε bs θ)]
  rw [div_le_iff₀ (by linarith [pi_pos])]
  have : π/4 ≤ dEnd ε bs θ := by linarith
  have L0 := h.L_nonneg
  have e : 4*ε*L/π*(π-θ)*dEnd ε bs θ ≥ 4*ε*L/π*(π-θ)*(π/4) :=
    mul_le_mul_of_nonneg_left this (by
      have := pi_pos
      exact mul_nonneg (div_nonneg (by positivity) this.le) (by linarith))
  have e2 : 4*ε*L/π*(π-θ)*(π/4)=ε*(L*(π-θ)) := by field_simp
  nlinarith

theorem PhaseHyp.phaseF_low (h : PhaseHyp ε B L c0 bc bs) {N : ℕ} {θ : ℝ} (h0 : 0<θ) (h1 : θ ≤ theta1 c0 L) :
    phaseF N ε bc bs θ ≤ N*θ-π+8*θ/(ε*c0) := by
  have := h.phase_low_ge h0 h1
  have e : 8*θ/(ε*c0)=2*(4*θ/(ε*c0)) := by ring
  unfold phaseF; linarith

theorem PhaseHyp.phaseF_high (h : PhaseHyp ε B L c0 bc bs) {N : ℕ} {θ : ℝ} (h1 : π/2 ≤ θ) (h2 : θ ≤ π) :
    N*θ-(π-θ) ≤ phaseF N ε bc bs θ := by
  have a := h.phase_high_abs h1 h2
  have : 4*ε*L/π*(π-θ) ≤ (π-θ)/2 := by
    have hs := h.small
    have p := pi_gt_three
    rw [div_mul_eq_mul_div,div_le_div_iff₀ pi_pos two_pos]
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ π-θ) (by linarith : (0:ℝ) ≤ π-3)]
  have := le_abs_self (phase ε bc bs θ)
  unfold phaseF; linarith

theorem phaseF_bounds (N : ℕ) (ε : ℝ) (bc bs : ℝ → ℝ) (θ : ℝ) :
    N*θ-π<phaseF N ε bc bs θ ∧ phaseF N ε bc bs θ<N*θ+π := by
  have := abs_lt.mp (phase_abs_lt ε bc bs θ)
  unfold phaseF; constructor <;> linarith [this.1,this.2]

/-- The size conditions on `N`: `N ≥ 1`, `Nε ≥ 4εC_φ/ε·ε`, `Nεc₀ ≥ 8`. -/
structure PhaseSize (N : ℕ) (ε c0 B L : ℝ) : Prop where
  one : 1 ≤ N
  lip : 4*phaseM c0 B L/ε ≤ N
  low : 8/(ε*c0) ≤ N

theorem PhaseHyp.phaseF_continuousOn (h : PhaseHyp ε B L c0 bc bs) (N : ℕ) {a b : ℝ} (ha : 0<a) (hb : b ≤ π) :
    ContinuousOn (phaseF N ε bc bs) (Icc a b) := by
  have hl : LipschitzOnWith (Real.toNNReal (N+2*(phaseM c0 B L/ε))) (phaseF N ε bc bs) (Icc a b) := by
    apply LipschitzOnWith.of_dist_le'
    intro x hx y hy
    rw [Real.dist_eq,Real.dist_eq]
    have l := h.phase_lip (ha.trans_le hx.1) (hx.2.trans hb) (ha.trans_le hy.1) (hy.2.trans hb)
    unfold phaseF
    calc |(N:ℝ)*x-2*phase ε bc bs x-((N:ℝ)*y-2*phase ε bc bs y)|
        = |(N:ℝ)*(x-y)-2*(phase ε bc bs x-phase ε bc bs y)| := by ring_nf
      _ ≤ |(N:ℝ)*(x-y)|+|2*(phase ε bc bs x-phase ε bc bs y)| := abs_sub _ _
      _ ≤ N*|x-y|+2*(phaseM c0 B L/ε*|x-y|) := by
          rw [abs_mul,abs_mul,abs_two,Nat.abs_cast]; gcongr
      _ = (N+2*(phaseM c0 B L/ε))*|x-y| := by ring
  exact hl.continuousOn

/-- **Exactly one frequency for each `0 ≤ j < N`**, with the angle
statements of Lemma st-spec. -/
theorem PhaseHyp.roots (h : PhaseHyp ε B L c0 bc bs) {N : ℕ} (hN : PhaseSize N ε c0 B L) (j : ℕ) (hj : j<N) :
    ∃ t ∈ Ioo 0 π,phaseF N ε bc bs t=j*π := by
  have hε := h.ε_pos
  have hc0 := h.c0_pos
  have t1 := h.theta1_pos
  have N1 : (1:ℝ) ≤ N := by exact_mod_cast hN.one
  set a := min (theta1 c0 L) (1/(N:ℝ))
  have a0 : 0<a := lt_min t1 (by positivity)
  have a1 : a ≤ theta1 c0 L := min_le_left _ _
  have a2 : a ≤ 1/(N:ℝ) := min_le_right _ _
  set b := π-1/(4*(N:ℝ))
  have b1 : π/2 ≤ b := by
    have : 1/(4*(N:ℝ)) ≤ 1/4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith [pi_gt_three]
  have b2 : b<π := by have : 0<1/(4*(N:ℝ)) := by positivity
                      linarith
  have ab : a ≤ b := a1.trans ((theta1_le c0 L).trans b1)
  have Fa : phaseF N ε bc bs a<j*π := by
    have := h.phaseF_low (N:=N) a0 a1
    have e1 : (N:ℝ)*a ≤ 1 := by
      rw [le_div_iff₀ (by positivity)] at a2; linarith
    have e2 : 8*a/(ε*c0) ≤ 1 := by
      have := hN.low
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ (by positivity)] at this
      rw [le_div_iff₀ (by positivity)] at a2
      nlinarith
    have : (0:ℝ) ≤ j*π := by positivity
    linarith [pi_gt_three]
  have Fb : (j:ℝ)*π<phaseF N ε bc bs b := by
    have := h.phaseF_high (N:=N) b1 b2.le
    have jN : (j:ℝ)+1 ≤ N := by exact_mod_cast hj
    have e : (N:ℝ)*b-(π-b)=N*π-1/4-1/(4*N) := by
      simp only [b]; field_simp; ring
    have q : 1/(4*(N:ℝ)) ≤ 1/4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    nlinarith [pi_gt_three]
  obtain ⟨t,ht,ft⟩ := intermediate_value_Icc ab (h.phaseF_continuousOn N a0 b2.le) ⟨Fa.le,Fb.le⟩
  exact ⟨t,⟨a0.trans_le ht.1,ht.2.trans_lt b2⟩,ft⟩

theorem PhaseHyp.root_unique (h : PhaseHyp ε B L c0 bc bs) {N : ℕ} (hN : PhaseSize N ε c0 B L)
    {t t' : ℝ} (ht : t ∈ Ioo 0 π) (ht' : t' ∈ Ioo 0 π) (e : phaseF N ε bc bs t=phaseF N ε bc bs t') :
    t=t' := by
  have N1 : (0:ℝ)<N := by have : (1:ℝ) ≤ N := by exact_mod_cast hN.one
                          linarith
  by_contra ne
  rcases lt_or_gt_of_ne ne with c|c
  · have := (h.phaseF_slope hN.lip ht.1 c.le ht'.2.le).1
    nlinarith
  · have := (h.phaseF_slope hN.lip ht'.1 c.le ht.2.le).1
    nlinarith

/-- **The angle statements of Lemma st-spec** for the root `t` of
`Nθ-2φ(θ)=jπ`: `θ_j ≍ (j+1)/N` and `π-θ_j ≍ (N-j)/N`. -/
theorem PhaseHyp.root_bounds (h : PhaseHyp ε B L c0 bc bs) {N : ℕ} (hN : PhaseSize N ε c0 B L)
    {t : ℝ} (ht : t ∈ Ioo 0 π) {j : ℕ} (hj : j<N) (e : phaseF N ε bc bs t=j*π) :
    theta1 c0 L*((j:ℝ)+1)/N ≤ t ∧ t ≤ ((j:ℝ)+1)*π/N ∧
      ((N:ℝ)-j)*π/(2*N) ≤ π-t ∧ π-t ≤ 2*((N:ℝ)-j)*π/N := by
  have hε := h.ε_pos
  have hc0 := h.c0_pos
  have t1 := h.theta1_pos
  have N1 : (1:ℝ) ≤ N := by exact_mod_cast hN.one
  have N0 : (0:ℝ)<N := by linarith
  have jN : (j:ℝ)+1 ≤ N := by exact_mod_cast hj
  have j0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
  have fb := phaseF_bounds N ε bc bs t
  rw [e] at fb
  have pp := pi_pos
  refine ⟨?_,?_,?_,?_⟩
  · rw [div_le_iff₀ N0]
    by_cases c : t ≤ theta1 c0 L
    · have l := h.phaseF_low (N:=N) ht.1 c
      rw [e] at l
      have q : 8*t/(ε*c0) ≤ N*t := by
        have := hN.low
        rw [div_le_iff₀ (by positivity)]
        rw [div_le_iff₀ (by positivity)] at this
        nlinarith [ht.1]
      have : ((j:ℝ)+1)*π ≤ 2*N*t := by nlinarith
      have tl := theta1_le c0 L
      nlinarith
    · push Not at c
      nlinarith
  · rw [le_div_iff₀ N0]; nlinarith [fb.1]
  · rw [div_le_iff₀ (by positivity)]
    by_cases c : π/2 ≤ t
    · have l := h.phaseF_high (N:=N) c ht.2.le
      rw [e] at l
      nlinarith
    · push Not at c
      nlinarith
  · rw [le_div_iff₀ N0]
    have : (1:ℝ) ≤ N-j := by linarith
    nlinarith [fb.2]

/-- **Spacing**: `|θ_j-θ_l| ≍ |j-l|/N`. -/
theorem PhaseHyp.root_spacing (h : PhaseHyp ε B L c0 bc bs) {N : ℕ} (hN : PhaseSize N ε c0 B L)
    {t t' : ℝ} (ht : t ∈ Ioo 0 π) (ht' : t' ∈ Ioo 0 π) (htt : t ≤ t') {j l : ℕ}
    (e : phaseF N ε bc bs t=j*π) (e' : phaseF N ε bc bs t'=l*π) :
    (N:ℝ)/2*(t'-t) ≤ ((l:ℝ)-j)*π ∧ ((l:ℝ)-j)*π ≤ 3*(N:ℝ)/2*(t'-t) := by
  have s := h.phaseF_slope hN.lip ht.1 htt ht'.2.le
  rw [e,e'] at s
  constructor <;> linarith [s.1,s.2]

/-! ### The end coefficients of the slab satisfy the hypotheses -/

/-- The Lipschitz constant of `b_c`, `b_s` from `endB_angle`. -/
def endLip (s C ε : ℝ) : ℝ := 4*lipConst s C+4*rowConst s C*(1+2*|ε| * lipConst s C)

/-- **The coefficients `b_c`, `b_s` of Lemma st-spec satisfy `PhaseHyp`.**
The lower bound `Σ_{kj}W^L_{kj}(0) ≥ 2c₀` is the input from the return
operator; the rest is the slab estimate of `SpecAngle`. -/
theorem endB_phaseHyp {N : ℕ} {s C ε c0 : ℝ} (hs : 0<s) (hC : 0 ≤ C)
    (WL : ℝ → Matrix (Fin N) (Fin N) ℝ)
    (hL : ∀ θ k j,|WL θ k j| ≤ C*Real.exp (-s*(((k:ℕ)+(j:ℕ) : ℕ):ℝ)))
    (hLip : ∀ θ θ' k j,|WL θ k j-WL θ' k j| ≤ C*Real.exp (-s*(((k:ℕ)+(j:ℕ) : ℕ):ℝ))*|θ-θ'|)
    (hpos : 2*c0 ≤ ∑ j,∑ k,WL 0 k j) (hc0 : 0<c0)
    (hε : 0<ε) (hε1 : ε ≤ 1) (hq : ε*rowConst s C ≤ 1/2) (hsm : ε*endLip s C ε ≤ 1/8)
    (hc : 4*ε*rowConst s C^2 ≤ c0) :
    PhaseHyp ε (4*rowConst s C) (endLip s C ε) c0
      (fun θ => endB θ ε (WL θ) (mirrorMat (WL θ)) (cosInput θ))
      (fun θ => endB θ ε (WL θ) (mirrorMat (WL θ)) (sinInput θ)) := by
  have aε : |ε|=ε := abs_of_pos hε
  have hq' : |ε| * rowConst s C ≤ 1/2 := by rw [aε]; exact hq
  have K0 := rowConst_nonneg (s:=s) hC
  have L0 := lipConst_nonneg (s:=s) hC
  have Bc := endB_angle hs hC ε WL hL hLip hq' cosInput cosInput_wn cosInput_wlip
  have Bs := endB_angle hs hC ε WL hL hLip hq' sinInput sinInput_wn sinInput_wlip
  have c0b := endB_cos_zero hs hC ε (hL 0) hq'
  refine
    { ε_pos := hε, ε_le := hε1, L_nonneg := ?_, B_nonneg := by positivity, c0_pos := hc0,
      bc_bd := Bc.1, bs_bd := Bs.1, bc_lip := Bc.2, bs_lip := Bs.2,
      bc_zero := ?_, bs_zero := endB_sin_zero ε _ _, bc_pi := endB_cos_pi ε _ _, small := hsm }
  · unfold endLip; positivity
  · rw [aε] at c0b
    have := (abs_le.mp c0b).1
    show c0 ≤ endB 0 ε (WL 0) (mirrorMat (WL 0)) (cosInput 0)
    linarith

theorem mirror_decay {N : ℕ} {s C : ℝ} {W : Matrix (Fin N) (Fin N) ℝ}
    (hL : ∀ k j,|W k j| ≤ C*Real.exp (-s*(((k:ℕ)+(j:ℕ) : ℕ):ℝ))) (k j : Fin N) :
    |mirrorMat W k j| ≤ C*Real.exp (-s*(((N-1-(k:ℕ))+(N-1-(j:ℕ)) : ℕ):ℝ)) := by
  have e : ((Fin.rev k:ℕ)+(Fin.rev j:ℕ))=(N-1-(k:ℕ))+(N-1-(j:ℕ)) := by
    simp only [Fin.val_rev]; omega
  have := hL (Fin.rev k) (Fin.rev j)
  rw [e] at this; exact this

/-- **Lemma st-spec, frequencies.** Under the slab hypotheses and for `N`
large, for every `0 ≤ j<N` there is exactly one `θ_j ∈ (0,π)` with
`Nθ_j-2φ(θ_j)=jπ`; it carries a solution of `(P+2cosθ_j)y=-ε(W^L+W^R)y`,
and `θ_j ≍ (j+1)/N`, `π-θ_j ≍ (N-j)/N`. -/
theorem st_spec_frequencies {N : ℕ} {s C ε c0 : ℝ} (hs : 0<s) (hC : 0 ≤ C)
    (WL : ℝ → Matrix (Fin N) (Fin N) ℝ)
    (hL : ∀ θ k j,|WL θ k j| ≤ C*Real.exp (-s*(((k:ℕ)+(j:ℕ) : ℕ):ℝ)))
    (hLip : ∀ θ θ' k j,|WL θ k j-WL θ' k j| ≤ C*Real.exp (-s*(((k:ℕ)+(j:ℕ) : ℕ):ℝ))*|θ-θ'|)
    (hpos : 2*c0 ≤ ∑ j,∑ k,WL 0 k j) (hc0 : 0<c0)
    (hε : 0<ε) (hε1 : ε ≤ 1) (hq : ε*rowConst s C ≤ 1/2) (hsm : ε*endLip s C ε ≤ 1/8)
    (hc : 4*ε*rowConst s C^2 ≤ c0) (hD : ε*duhamelConst s C<1)
    (hN : PhaseSize N ε c0 (4*rowConst s C) (endLip s C ε)) (j : ℕ) (hj : j<N) :
    ∃ θ ∈ Set.Ioo 0 Real.pi,
      N*θ-2*endPhase θ ε (WL θ) (mirrorMat (WL θ))=j*Real.pi ∧
      (∀ θ' ∈ Set.Ioo 0 Real.pi,
        N*θ'-2*endPhase θ' ε (WL θ') (mirrorMat (WL θ'))=j*Real.pi → θ'=θ) ∧
      (let y := fullSolve θ ε (WL θ) (mirrorMat (WL θ)) (phaseInput θ (endPhase θ ε (WL θ) (mirrorMat (WL θ))))
       (pathMatrix N-(-2*Real.cos θ) • (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ slabVec N y=
        -(ε • ((WL θ+mirrorMat (WL θ)) *ᵥ slabVec N y))) ∧
      theta1 c0 (endLip s C ε)*((j:ℝ)+1)/N ≤ θ ∧ θ ≤ ((j:ℝ)+1)*Real.pi/N ∧
      ((N:ℝ)-j)*Real.pi/(2*N) ≤ Real.pi-θ ∧ Real.pi-θ ≤ 2*((N:ℝ)-j)*Real.pi/N := by
  have h := endB_phaseHyp hs hC WL hL hLip hpos hc0 hε hε1 hq hsm hc
  have eqF (t : ℝ) : N*t-2*endPhase t ε (WL t) (mirrorMat (WL t))=
      phaseF N ε (fun θ => endB θ ε (WL θ) (mirrorMat (WL θ)) (cosInput θ))
        (fun θ => endB θ ε (WL θ) (mirrorMat (WL θ)) (sinInput θ)) t := rfl
  obtain ⟨t,ht,ft⟩ := h.roots hN j hj
  refine ⟨t,ht,by rw [eqF]; exact ft,fun t' ht' e' => ?_,?_,h.root_bounds hN ht hj ft⟩
  · rw [eqF] at e'
    exact h.root_unique hN ht' ht (e'.trans ft.symm)
  · have hd : 0<2*Real.sin (t/2)-ε*endB t ε (WL t) (mirrorMat (WL t)) (sinInput t) :=
      lt_of_lt_of_le (by linarith [ht.1]) (h.dEnd_ge ht.1.le ht.2.le)
    exact quantized_eigenvector t ε hs hC (hL t) (mirror_decay (hL t)) (by rw [abs_of_pos hε]; exact hD)
      (fun _ _ => rfl) hd (by rw [eqF]; exact ft)

end
end SlabHeat3D
