import SlabHeat3D.M4QSample
import SlabHeat3D.M4RetSign3

/-!
# M4, le:dir-return: the weighted links are Hölder

The weighted link `w(k)=\frac12∑_sg_s(k)e^{isΩt}/Ω²` of a leg whose weight `g_s` is bounded and
`1/4`-Hölder in the chord distance is itself bounded and `1/4`-Hölder, with constant
`G·6(|t|/ν²+2/ν³)/ν+L_g/ν²` (the bare amplitude `e^{isΩt}/Ω²` as in `link_holder`). This is the
input of the sampled-cube rate `qsample` for the weighted periodic return.
-/

namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology FejerHolder
noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped ComplexConjugate
variable {ν : ℝ}

theorem expq {φ φ' w w' : ℝ} (p : 0<ν) (hw : ν ≤ w) (hw' : ν ≤ w') :
    ‖Complex.exp ((φ:ℂ)*Complex.I)/(w:ℂ)^2-Complex.exp ((φ':ℂ)*Complex.I)/(w':ℂ)^2‖ ≤
      |φ-φ'|/ν^2+2/ν^3*|w-w'| := by
  have w0 : 0<w := p.trans_le hw
  have w0' : 0<w' := p.trans_le hw'
  have hz : (w:ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 w0.ne'
  have hz' : (w':ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 w0'.ne'
  have e : Complex.exp ((φ:ℂ)*Complex.I)/(w:ℂ)^2-Complex.exp ((φ':ℂ)*Complex.I)/(w':ℂ)^2=
      Complex.exp ((φ':ℂ)*Complex.I)*(Complex.exp (Complex.I*((φ-φ':ℝ):ℂ))-1)/(w:ℂ)^2+
        Complex.exp ((φ':ℂ)*Complex.I)*(((w'-w)*(w'+w)/(w^2*w'^2):ℝ):ℂ) := by
    rw [mul_sub,mul_one,← Complex.exp_add]
    push_cast
    field_simp
    ring_nf
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_div,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,norm_pow,Complex.norm_real,
      Real.norm_of_nonneg w0.le]
    have := Real.norm_exp_I_mul_ofReal_sub_one_le (x:=φ-φ')
    rw [Real.norm_eq_abs] at this
    exact div_le_div₀ (abs_nonneg _) this (by positivity) (by nlinarith)
  · rw [norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_mul,
      abs_of_pos (by positivity : (0:ℝ)<w'+w),abs_of_pos (by positivity : (0:ℝ)<w^2*w'^2),abs_sub_comm]
    have k : (w'+w)/(w^2*w'^2) ≤ 2/ν^3 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have a1 : ν^3 ≤ w*w'^2 := by
        calc ν^3=ν*ν^2 := by ring
          _ ≤ w*w'^2 := mul_le_mul hw (by nlinarith) (by positivity) w0.le
      have a2 : ν^3 ≤ w^2*w' := by
        calc ν^3=ν^2*ν := by ring
          _ ≤ w^2*w' := mul_le_mul (by nlinarith) hw' p.le (by positivity)
      nlinarith
    rw [mul_div_assoc,mul_comm]
    exact mul_le_mul_of_nonneg_right k (abs_nonneg _)

/-- **The signed bare amplitude is Hölder**. -/
theorem sAmp_holder (p : 0<ν) (b : Bool) (t : ℝ) (x y : SlabWave) :
    ‖sAmp ν b (t,x)-sAmp ν b (t,y)‖ ≤ 6*(|t|/ν^2+2/ν^3)/ν*(ch3 x y)^(1/4:ℝ) := by
  set w := bareFrequency ν (0,x)
  set w' := bareFrequency ν (0,y)
  have hw := freq_lower p x
  have hw' := freq_lower p y
  have h := expq (φ:=waveSign b*t*w) (φ':=waveSign b*t*w') p hw hw'
  have ha : abs (waveSign b*t*w-waveSign b*t*w')=abs t*abs (w-w') := by
    rw [show waveSign b*t*w-waveSign b*t*w'=waveSign b*(t*(w-w')) by ring,abs_mul,abs_mul]
    have : |waveSign b|=1 := by cases b <;> simp [waveSign]
    rw [this,one_mul]
  simp only [sAmp]
  refine h.trans ?_
  rw [ha]
  have hs : |w-w'| ≤ |w^2-w'^2|/(2*ν) := by
    rw [le_div_iff₀ (by positivity),show w^2-w'^2=(w-w')*(w+w') by ring,abs_mul,
      abs_of_pos (by linarith : (0:ℝ)<w+w')]
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have hq := freq_sq_diff p x y
  have hA : 0 ≤ |t|/ν^2+2/ν^3 := by positivity
  have hw2 : |w-w'| ≤ 12*(ch3 x y)^(1/4:ℝ)/(2*ν) := hs.trans (div_le_div_of_nonneg_right hq (by positivity))
  calc abs t*abs (w-w')/ν^2+2/ν^3*abs (w-w') = (|t|/ν^2+2/ν^3)*abs (w-w') := by ring
    _ ≤ (|t|/ν^2+2/ν^3)*(12*(ch3 x y)^(1/4:ℝ)/(2*ν)) := mul_le_mul_of_nonneg_left hw2 hA
    _ = _ := by field_simp; ring

/-- The weighted link `\frac12∑_sg_s(k)e^{isΩt}/Ω²` as a packet function. -/
def wlk (ν : ℝ) (g : Bool → SlabWave → ℂ) (t : ℝ) : PacketPoint → ℂ :=
  fun x => (g true x.2*sAmp ν true (t,x.2)+g false x.2*sAmp ν false (t,x.2))/2

theorem wlk_slink (g : Bool → SlabWave → ℂ) (t : ℝ) (x : PacketPoint) :
    wlk ν g t x=(slink ν true (g true) t x+slink ν false (g false) t x)/2 := rfl

variable {g : Bool → SlabWave → ℂ} {G Lg : ℝ}

theorem wlk_bound (p : 0<ν) (hg : ∀ b k,‖g b k‖ ≤ G) (t : ℝ) (k : SlabWave) : ‖wlk ν g t (0,k)‖ ≤ G*(1/ν^2) := by
  rw [wlk_slink,norm_div,show ‖(2:ℂ)‖=2 by norm_num]
  have h1 := slink_bound p (hg true) true t k
  have h2 := slink_bound p (hg false) false t k
  have := norm_add_le (slink ν true (g true) t (0,k)) (slink ν false (g false) t (0,k))
  linarith

theorem wlk_cont (p : 0<ν) (hc : ∀ b,Continuous (g b)) :
    Continuous fun x : ℝ × SlabWave => wlk ν g x.1 (0,x.2) := by
  simp only [wlk_slink]
  exact ((slink_cont p (hc true) true).add (slink_cont p (hc false) false)).div_const _

/-- **The weighted link is Hölder.** -/
theorem wlk_holder (p : 0<ν) (hG : 0 ≤ G) (hg : ∀ b k,‖g b k‖ ≤ G)
    (hL : ∀ b x y,‖g b x-g b y‖ ≤ Lg*(ch3 x y)^(1/4:ℝ)) (t : ℝ) (x y : SlabWave) :
    ‖wlk ν g t (0,x)-wlk ν g t (0,y)‖ ≤ (G*(6*(|t|/ν^2+2/ν^3)/ν)+Lg*(1/ν^2))*(ch3 x y)^(1/4:ℝ) := by
  have one : ∀ b,‖g b x*sAmp ν b (t,x)-g b y*sAmp ν b (t,y)‖ ≤
      (G*(6*(|t|/ν^2+2/ν^3)/ν)+Lg*(1/ν^2))*(ch3 x y)^(1/4:ℝ) := by
    intro b
    have e : g b x*sAmp ν b (t,x)-g b y*sAmp ν b (t,y)=
        g b x*(sAmp ν b (t,x)-sAmp ν b (t,y))+(g b x-g b y)*sAmp ν b (t,y) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    calc ‖g b x‖*‖sAmp ν b (t,x)-sAmp ν b (t,y)‖+‖g b x-g b y‖*‖sAmp ν b (t,y)‖
        ≤ G*(6*(|t|/ν^2+2/ν^3)/ν*(ch3 x y)^(1/4:ℝ))+Lg*(ch3 x y)^(1/4:ℝ)*(1/ν^2) :=
          add_le_add (mul_le_mul (hg b x) (sAmp_holder p b t x y) (norm_nonneg _) hG)
            (mul_le_mul (hL b x y) (sAmp_bound p b _) (norm_nonneg _) ((norm_nonneg _).trans (hL b x y)))
      _ = _ := by ring
  have e : wlk ν g t (0,x)-wlk ν g t (0,y)=((g true x*sAmp ν true (t,x)-g true y*sAmp ν true (t,y))+
      (g false x*sAmp ν false (t,x)-g false y*sAmp ν false (t,y)))/2 := by
    simp only [wlk]; ring
  rw [e,norm_div,show ‖(2:ℂ)‖=2 by norm_num]
  have := norm_add_le (g true x*sAmp ν true (t,x)-g true y*sAmp ν true (t,y))
    (g false x*sAmp ν false (t,x)-g false y*sAmp ν false (t,y))
  linarith [one true,one false]

end
end SlabHeat3D.EulerSum
