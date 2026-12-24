import SlabHeat3D.M4Ret2WtD

/-!
# M4, le:dir-return second line: the concrete weights are Hölder, bounded and symmetric

The hypotheses `hLh`, `w.cont`, `w.bound` and `hg` of `ret2_fullF` for the weights `1`, `Ω^2T_E` and
`-sΩT_O` of eq:dir-S. A character `e^{iq·k}` is Lipschitz in the chord metric with constant `|q|_1`
(`stepWave_chlip`); `Ω≥ν` makes `Ω=\sqrt{Ω^2}` Lipschitz (`om_chlip`); and the chord distance is at
most `12^{1/4}ch_3^{1/4}` (`chlip_holder`).
-/

namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Real NNReal ENNReal ComplexConjugate

/-- Lipschitz in the chord distance `\sqrt{ch_3}`. -/
def ChLip (L : ℝ) (g : SlabWave → ℂ) : Prop := ∀ x y,‖g x-g y‖ ≤ L*Real.sqrt (FejerHolder.ch3 x y)

theorem mul_sub_le' (a a' b b' : ℂ) : ‖a*b-a'*b'‖ ≤ ‖a-a'‖*‖b‖+‖a'‖*‖b-b'‖ := by
  have : a*b-a'*b'=(a-a')*b+a'*(b-b') := by ring
  rw [this]; refine (norm_add_le _ _).trans ?_; rw [norm_mul,norm_mul]

theorem fourier_lip (n : ℤ) (x y : WaveCircle) :
    ‖fourier n x-fourier n y‖ ≤ |(n:ℝ)| *‖fourier 1 x-fourier 1 y‖ := by
  induction n using Int.induction_on with
  | zero => simp
  | succ i ih =>
    have e : ∀ z : WaveCircle,fourier ((i:ℤ)+1) z=fourier (i:ℤ) z*fourier 1 z := fun z => by
      rw [fourier_add]
    rw [e,e]
    refine (mul_sub_le' _ _ _ _).trans ?_
    have h1 : ‖(fourier (i:ℤ)) x‖=1 := by simp
    have h2 : ‖(fourier (1:ℤ)) x‖=1 := by simp
    have h3 : ‖(fourier (i:ℤ)) y‖=1 := by simp
    rw [h2,h3,mul_one,one_mul]
    push_cast
    rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ (i:ℝ)+1)]
    rw [show |(((i:ℤ):ℝ))|=(i:ℝ) by simp] at ih
    linarith
  | pred i ih =>
    have e : ∀ z : WaveCircle,fourier (-(i:ℤ)-1) z=fourier (-(i:ℤ)) z*fourier (-1) z := fun z => by
      rw [← fourier_add]; ring_nf
    rw [e,e]
    refine (mul_sub_le' _ _ _ _).trans ?_
    have h2 : ‖(fourier (-1:ℤ)) x‖=1 := by simp
    have h3 : ‖(fourier (-(i:ℤ))) y‖=1 := by simp
    have h4 : ‖fourier (-1:ℤ) x-fourier (-1) y‖=‖fourier 1 x-fourier 1 y‖ := by
      rw [fourier_neg,fourier_neg,← map_sub,RCLike.norm_conj]
    rw [h2,h3,h4,mul_one,one_mul]
    push_cast
    rw [show -(i:ℝ)-1=-((i:ℝ)+1) by ring,abs_neg,abs_of_nonneg (by positivity : (0:ℝ) ≤ (i:ℝ)+1)]
    rw [show |((-(i:ℤ):ℤ):ℝ)|=(i:ℝ) by simp] at ih
    linarith

theorem stepWave_chlip (q : RelativeStep) :
    ChLip (|(q.1:ℝ)|+|(q.2.1:ℝ)|+|(q.2.2:ℝ)|) (stepWave q) := fun x y => by
  obtain ⟨a,b,c⟩ := chord_le_ch3 x y
  have u : ∀ (n : ℤ) (z : WaveCircle),‖fourier n z‖=1 := fun n z => by simp
  unfold stepWave
  refine (mul_sub_le' _ _ _ _).trans ?_
  simp only [norm_mul,u,mul_one,one_mul]
  have i := (mul_sub_le' (fourier q.2.1 x.2.1) (fourier q.2.1 y.2.1) (fourier q.2.2 x.2.2) (fourier q.2.2 y.2.2))
  rw [u,u,mul_one,one_mul] at i
  have f1 := fourier_lip q.1 x.1 y.1
  have f2 := fourier_lip q.2.1 x.2.1 y.2.1
  have f3 := fourier_lip q.2.2 x.2.2 y.2.2
  have p1 := mul_le_mul_of_nonneg_left a (abs_nonneg (q.1:ℝ))
  have p2 := mul_le_mul_of_nonneg_left b (abs_nonneg (q.2.1:ℝ))
  have p3 := mul_le_mul_of_nonneg_left c (abs_nonneg (q.2.2:ℝ))
  nlinarith

theorem chlip_mono {L L' : ℝ} {g : SlabWave → ℂ} (h : ChLip L g) (hL : L ≤ L') : ChLip L' g := fun x y =>
  (h x y).trans (mul_le_mul_of_nonneg_right hL (Real.sqrt_nonneg _))

theorem chlip_add {L L' : ℝ} {g g' : SlabWave → ℂ} (h : ChLip L g) (h' : ChLip L' g') :
    ChLip (L+L') (fun k => g k+g' k) := fun x y => by
  have : g x+g' x-(g y+g' y)=(g x-g y)+(g' x-g' y) := by ring
  rw [this]; refine (norm_add_le _ _).trans ?_; have := h x y; have := h' x y; linarith

theorem chlip_mul {L L' B B' : ℝ} {g g' : SlabWave → ℂ} (h : ChLip L g) (h' : ChLip L' g')
    (hB : ∀ k,‖g k‖ ≤ B) (hB' : ∀ k,‖g' k‖ ≤ B') (hL : 0 ≤ L) :
    ChLip (L*B'+B*L') (fun k => g k*g' k) := fun x y => by
  refine (mul_sub_le' _ _ _ _).trans ?_
  have s := Real.sqrt_nonneg (FejerHolder.ch3 x y)
  have a := mul_le_mul (h x y) (hB' x) (norm_nonneg _) (mul_nonneg hL s)
  have b := mul_le_mul (hB y) (h' x y) (norm_nonneg _) ((norm_nonneg _).trans (hB y))
  nlinarith

theorem chlip_const (a : ℂ) : ChLip 0 (fun _ => a) := fun x y => by simp

theorem chlip_smul {L : ℝ} {g : SlabWave → ℂ} (h : ChLip L g) (a : ℂ) :
    ChLip (‖a‖*L) (fun k => a*g k) := fun x y => by
  rw [← mul_sub,norm_mul,mul_assoc]; exact mul_le_mul_of_nonneg_left (h x y) (norm_nonneg _)

theorem frep_chlip {N : ℝ} {g : SlabWave → ℂ} (h : FRep N g) : ∃ L,0 ≤ L ∧ ChLip L g := by
  obtain ⟨κ,F,c,q,e,-⟩ := h
  refine ⟨∑ i ∈ F,‖c i‖*(|((q i).1:ℝ)|+|((q i).2.1:ℝ)|+|((q i).2.2:ℝ)|),
    sum_nonneg fun i _ => by positivity,fun x y => ?_⟩
  rw [e,e,← sum_sub_distrib,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← mul_sub,norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (stepWave_chlip (q i) x y) (norm_nonneg _)

/-! ### `Ω` -/

theorem om_ge {ν : ℝ} (hν : 0<ν) (k : SlabWave) : ν ≤ om ν k := by
  have h : ν^2 ≤ om ν k^2 := by
    rw [om_sq']; have := abs_le.1 (cw3_le k); have m : 0 < ν^2+6 := by positivity
    field_simp; nlinarith
  have := Real.sqrt_nonneg (ν^2+6)
  nlinarith [show 0 ≤ om ν k from Real.sqrt_nonneg _]

theorem om_le {ν : ℝ} (k : SlabWave) : om ν k ≤ Real.sqrt (ν^2+12) := by
  have h : om ν k^2 ≤ ν^2+12 := by
    rw [om_sq']; have := abs_le.1 (cw3_le k); have m : 0 < ν^2+6 := by positivity
    field_simp; nlinarith
  calc om ν k=Real.sqrt (om ν k^2) := (Real.sqrt_sq (Real.sqrt_nonneg _)).symm
    _ ≤ _ := Real.sqrt_le_sqrt h

theorem re_lip (x y : WaveCircle) : |(fourier 1 x).re-(fourier 1 y).re| ≤ ‖fourier 1 x-fourier 1 y‖ := by
  rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _

theorem om_chlip {ν : ℝ} (hν : 0<ν) : ChLip (3/ν) (fun k => (om ν k:ℂ)) := fun x y => by
  obtain ⟨a,b,c⟩ := chord_le_ch3 x y
  have d : |cw3 x-cw3 y| ≤ 3*Real.sqrt (FejerHolder.ch3 x y) := by
    have := re_lip x.1 y.1; have := re_lip x.2.1 y.2.1; have := re_lip x.2.2 y.2.2
    unfold cw3; rw [abs_le] at *; constructor <;> linarith
  have m : 0 < ν^2+6 := by positivity
  have sq : om ν x^2-om ν y^2=-2*(cw3 x-cw3 y) := by rw [om_sq',om_sq']; field_simp; ring
  have gx := om_ge hν x; have gy := om_ge hν y
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have pr : |om ν x-om ν y| *(om ν x+om ν y)=2*|cw3 x-cw3 y| := by
    rw [← abs_of_pos (by linarith : 0 < om ν x+om ν y),← abs_mul,
      show (om ν x-om ν y)*(om ν x+om ν y)=om ν x^2-om ν y^2 by ring,sq,abs_mul]; norm_num
  rw [div_mul_eq_mul_div,le_div_iff₀ hν]
  have h0 := abs_nonneg (om ν x-om ν y)
  nlinarith

/-! ### Hölder form and the weights -/

theorem ch3_le (x y : SlabWave) : FejerHolder.ch3 x y ≤ 12 := by
  have u : ∀ a b : WaveCircle,chordSq a b ≤ 4 := fun a b => by
    unfold chordSq
    have : ‖fourier 1 a-fourier 1 b‖ ≤ 2 := (norm_sub_le _ _).trans (by simp; norm_num)
    nlinarith [norm_nonneg (fourier 1 a-fourier 1 b)]
  unfold FejerHolder.ch3; linarith [u x.1 y.1,u x.2.1 y.2.1,u x.2.2 y.2.2]

theorem ch3_nonneg' (x y : SlabWave) : 0 ≤ FejerHolder.ch3 x y := by
  unfold FejerHolder.ch3 chordSq; positivity

theorem sqrt_le_holder (x y : SlabWave) :
    Real.sqrt (FejerHolder.ch3 x y) ≤ (12:ℝ)^(1/4:ℝ)*(FejerHolder.ch3 x y)^(1/4:ℝ) := by
  have h0 := ch3_nonneg' x y
  rw [Real.sqrt_eq_rpow,show (1/2:ℝ)=1/4+1/4 by norm_num,Real.rpow_add' h0 (by norm_num)]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow h0 (ch3_le x y) (by norm_num))
    (Real.rpow_nonneg h0 _)

theorem chlip_holder {L : ℝ} {g : SlabWave → ℝ} (hL : 0 ≤ L) (h : ChLip L (rcw g)) (x y : SlabWave) :
    |g x-g y| ≤ (L*(12:ℝ)^(1/4:ℝ))*(FejerHolder.ch3 x y)^(1/4:ℝ) := by
  have := h x y
  simp only [rcw,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at this
  rw [mul_assoc]; exact this.trans (mul_le_mul_of_nonneg_left (sqrt_le_holder x y) hL)

theorem holder_even {ν : ℝ} {T : SlabWave → ℝ} (hT : PWSum T) :
    ∃ L,0 ≤ L ∧ ∀ x y,|om ν x^2*T x-om ν y^2*T y| ≤ L*(FejerHolder.ch3 x y)^(1/4:ℝ) := by
  obtain ⟨N,hN⟩ := frep_pw hT
  obtain ⟨L,hL,h⟩ := frep_chlip (frep_mul (frep_omsq ν) hN)
  refine ⟨L*(12:ℝ)^(1/4:ℝ),by positivity,fun x y => chlip_holder (g:=fun k => om ν k^2*T k) hL
    (fun x y => ?_) x y⟩
  have := h x y; simp only [rcw]; push_cast at this ⊢; exact this

theorem holder_odd {ν : ℝ} (hν : 0<ν) {T : SlabWave → ℝ} (hT : PWSum T) (s : Bool) :
    ∃ L,0 ≤ L ∧ ∀ x y,|-(waveSign s*om ν x*T x)-(-(waveSign s*om ν y*T y))| ≤
      L*(FejerHolder.ch3 x y)^(1/4:ℝ) := by
  obtain ⟨N,hN⟩ := frep_pw hT
  obtain ⟨L,hL,h⟩ := frep_chlip (frep_mul (frep_const (-(waveSign s:ℂ))) hN)
  have hB := frep_bound (frep_mul (frep_const (-(waveSign s:ℂ))) hN)
  have m := chlip_mul (om_chlip hν) h (B:=Real.sqrt (ν^2+12)) (B':=‖-(waveSign s:ℂ)‖*N)
    (fun k => by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ om ν k from Real.sqrt_nonneg _)]; exact om_le k)
    hB (by positivity)
  have hL' : 0 ≤ 3/ν*(‖-(waveSign s:ℂ)‖*N)+Real.sqrt (ν^2+12)*L := by
    have := frep_nonneg hN; positivity
  refine ⟨_,mul_nonneg hL' (by positivity),fun x y => chlip_holder (g:=fun k => -(waveSign s*om ν k*T k)) hL'
    (fun x y => ?_) x y⟩
  have := m x y; simp only [rcw]; push_cast at this ⊢
  have e : ∀ k,-((waveSign s:ℂ)*(om ν k:ℂ)*(T k:ℂ))=(om ν k:ℂ)*(-(waveSign s:ℂ)*(T k:ℂ)) := fun k => by ring
  rw [e,e]; exact this

theorem bound_even {ν : ℝ} {T : SlabWave → ℝ} {B : ℝ} (hT : ∀ k,|T k| ≤ B) (k : SlabWave) :
    |om ν k^2*T k| ≤ (ν^2+12)*B := by
  have h1 : om ν k^2 ≤ ν^2+12 := by
    have := om_le (ν:=ν) k
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ ν^2+12 by positivity),Real.sqrt_nonneg (ν^2+12),
      show 0 ≤ om ν k from Real.sqrt_nonneg _]
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul h1 (hT k) (abs_nonneg _) (by positivity)

theorem bound_odd {ν : ℝ} {T : SlabWave → ℝ} {B : ℝ} (hT : ∀ k,|T k| ≤ B) (s : Bool) (k : SlabWave) :
    |-(waveSign s*om ν k*T k)| ≤ Real.sqrt (ν^2+12)*B := by
  have hs : |waveSign s|=1 := by cases s <;> simp [waveSign]
  rw [abs_neg,abs_mul,abs_mul,hs,one_mul,abs_of_nonneg (show 0 ≤ om ν k from Real.sqrt_nonneg _)]
  exact mul_le_mul (om_le k) (hT k) (abs_nonneg _) (Real.sqrt_nonneg _)

theorem om_neg {ν : ℝ} (k : SlabWave) : om ν (-k)=om ν k := by
  simp only [om,bareFrequency,limitingNormalMass,Prod.snd_neg,Prod.fst_neg]
  have : ∀ z : WaveCircle,(fourier 1 (-z)).re=(fourier 1 z).re := fun z => by
    rw [fourier_apply,smul_neg,fourier_neg',Complex.conj_re]
  rw [this,this,this]

theorem om_cont (ν : ℝ) : Continuous (om ν) :=
  (dispersion_cont ν).comp (continuous_const.prodMk continuous_id)

theorem sym_even {ν : ℝ} {T : SlabWave → ℝ} (hT : ∀ k,T (-k)=T k) (k : SlabWave) :
    om ν (-k)^2*T (-k)=om ν k^2*T k := by rw [om_neg,hT]

theorem sym_odd {ν : ℝ} {T : SlabWave → ℝ} (hT : ∀ k,T (-k)=-T k) (s : Bool) (k : SlabWave) :
    -(waveSign (!s)*om ν (-k)*T (-k))=-(waveSign s*om ν k*T k) := by
  rw [om_neg,hT]; cases s <;> simp [waveSign]

end
end SlabHeat3D.EulerSum
