import SlabHeat3D.M4DSymbol
import SlabHeat3D.M4FejerHolder

/-!
# M4: le:gr-fourier — the arccos-clip substitution

growing.tex, proof of le:gr-fourier: "On `1≤|ξ|≤√13` write the first wave
number as `arccos(clip_{[-1,1]}((7-2cos k_2-2cos k_3-ξ^2)/2))` and put
`s=sign ξ`. This expresses `d_s^T` as a `½`-Hölder function of `(ξ,k_⊥)` with
constant at most `C(1+T)^C`, including the points where the normal group
velocity vanishes."

General `ν`: `Ω^2=ν^2+6-2∑cos k_i`, so the first cosine is
`(ν^2+6-2cos k_2-2cos k_3-ξ^2)/2` at `ξ=Ω`; the paper's numbers are `ν=1`.
-/

namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Real
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped ComplexConjugate
variable {ν : ℝ}

/-- `cos x` on the wave circle. -/
def cosR (x : WaveCircle) : ℝ := (fourier 1 x).re

def clip (c : ℝ) : ℝ := max (-1) (min 1 c)

theorem clip_mem (c : ℝ) : -1 ≤ clip c ∧ clip c ≤ 1 := by
  unfold clip; constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

theorem clip_lip (c c' : ℝ) : abs (clip c-clip c') ≤ abs (c-c') := by
  unfold clip
  rw [max_comm (-1),max_comm (-1)]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  simp

theorem clip_of_mem {c : ℝ} (h1 : -1 ≤ c) (h2 : c ≤ 1) : clip c=c := by
  unfold clip; rw [min_eq_right h2,max_eq_right h1]

/-- The first cosine as a function of `(ξ,k_⊥)`. -/
def cN (ν ξ : ℝ) (k2 k3 : WaveCircle) : ℝ := clip ((ν^2+6-2*cosR k2-2*cosR k3-ξ^2)/2)

/-- The first wave number `arccos(clip(⋯))`. -/
def aN (ν ξ : ℝ) (k2 k3 : WaveCircle) : WaveCircle := (Real.arccos (cN ν ξ k2 k3) : WaveCircle)

/-- **The substituted symbol** `G_s(ξ,k_⊥)=d_s^T(arccos(clip(⋯)),k_⊥)`. -/
def Gs (ν T : ℝ) (s : Bool) (ξ : ℝ) (k2 k3 : WaveCircle) : ℂ := dT ν T (aN ν ξ k2 k3,k2,k3) s

theorem fourier_arccos {c : ℝ} (h1 : -1 ≤ c) (h2 : c ≤ 1) :
    fourier 1 (Real.arccos c : WaveCircle)=c+Real.sqrt (1-c^2)*Complex.I := by
  rw [fourier_coe_apply]
  have : 2*(π:ℂ)*Complex.I*((1:ℤ):ℂ)*(Real.arccos c:ℂ)/(2*π:ℝ)=(Real.arccos c:ℂ)*Complex.I := by
    push_cast; field_simp
  rw [this,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,Real.cos_arccos h1 h2,Real.sin_arccos]

theorem fourier_re_im (x : WaveCircle) : fourier 1 x=(cosR x:ℂ)+(fourier 1 x).im*Complex.I := by
  unfold cosR; exact (Complex.re_add_im _).symm

theorem cosR_sq (x : WaveCircle) : cosR x^2+(fourier 1 x).im^2=1 := by
  have h : ‖fourier 1 x‖=1 := Circle.norm_coe _
  rw [Complex.norm_def,Real.sqrt_eq_one,Complex.normSq_apply] at h
  unfold cosR; nlinarith

theorem cosR_mem (x : WaveCircle) : -1 ≤ cosR x ∧ cosR x ≤ 1 := by
  have := cosR_sq x
  constructor <;> nlinarith [sq_nonneg (cosR x+1),sq_nonneg (cosR x-1),sq_nonneg (fourier 1 x).im]

theorem fourier_one_inj1 {x y : WaveCircle} (h : fourier 1 x=fourier 1 y) : x=y := by
  have hT : (2*π:ℝ) ≠ 0 := by positivity
  apply AddCircle.injective_toCircle hT
  have e : ∀ z : WaveCircle,fourier 1 z=AddCircle.toCircle z := fun z => by rw [fourier_apply,one_zsmul]
  rw [e,e] at h
  exact Subtype.ext h

theorem fourier_neg_conj (x : WaveCircle) : fourier 1 (-x)=conj (fourier 1 x) := by
  rw [fourier_apply,smul_neg]; exact fourier_neg'

/-- **The substitution recovers the symbol**: `G_s(Ω(k),k_⊥)=d_s^T(k)`. -/
theorem Gs_rep (p : 0<ν) (T : ℝ) (s : Bool) (k : SlabWave) :
    Gs ν T s (om ν k) k.2.1 k.2.2=dT ν T k s := by
  unfold Gs
  have hc : cN ν (om ν k) k.2.1 k.2.2=cosR k.1 := by
    unfold cN
    have e := omega_sq p k
    simp only [om] at *
    rw [e]
    have : (ν^2+6-2*cosR k.2.1-2*cosR k.2.2-(ν^2+6-2*((fourier 1 k.1).re+((fourier 1 k.2.1).re+
      (fourier 1 k.2.2).re))))/2=cosR k.1 := by unfold cosR; ring
    rw [this]; exact clip_of_mem (cosR_mem _).1 (cosR_mem _).2
  have hf := fourier_arccos (cosR_mem k.1).1 (cosR_mem k.1).2
  have hs := cosR_sq k.1
  have him : (fourier 1 k.1).im^2=Real.sqrt (1-cosR k.1^2)^2 := by
    rw [Real.sq_sqrt (by nlinarith [sq_nonneg (fourier 1 k.1).im])]; linarith
  unfold aN; rw [hc]
  rcases le_total 0 (fourier 1 k.1).im with h|h
  · have : (fourier 1 k.1).im=Real.sqrt (1-cosR k.1^2) :=
      (pow_left_inj₀ h (Real.sqrt_nonneg _) two_ne_zero).1 him
    have hk : (Real.arccos (cosR k.1) : WaveCircle)=k.1 := by
      apply fourier_one_inj1; rw [hf,fourier_re_im k.1,this]
    rw [hk]
  · have : -(fourier 1 k.1).im=Real.sqrt (1-cosR k.1^2) :=
      (pow_left_inj₀ (by linarith) (Real.sqrt_nonneg _) two_ne_zero).1 (by rw [neg_sq]; exact him)
    have hk : (Real.arccos (cosR k.1) : WaveCircle)=-k.1 := by
      apply fourier_one_inj1
      rw [hf,fourier_neg_conj,fourier_re_im k.1,← this]
      simp [Complex.conj_ofReal]
    rw [hk]
    exact dT_refl1 p T k s

theorem sqrt_sub_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : abs (Real.sqrt x-Real.sqrt y) ≤ Real.sqrt (abs (x-y)) := by
  have key : ∀ {a b : ℝ},0 ≤ a → 0 ≤ b → b ≤ a → Real.sqrt a-Real.sqrt b ≤ Real.sqrt (a-b) := by
    intro a b ha hb hab
    have h1 := Real.sq_sqrt ha; have h2 := Real.sq_sqrt hb; have h3 := Real.sq_sqrt (sub_nonneg.2 hab)
    have s1 := Real.sqrt_nonneg a; have s2 := Real.sqrt_nonneg b; have s3 := Real.sqrt_nonneg (a-b)
    have : Real.sqrt a ≤ Real.sqrt b+Real.sqrt (a-b) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt b+Real.sqrt (a-b))]
      apply Real.sqrt_le_sqrt; nlinarith
    linarith
  rcases le_total y x with h|h
  · have hm : Real.sqrt y ≤ Real.sqrt x := Real.sqrt_le_sqrt h
    rw [abs_of_nonneg (by linarith),abs_of_nonneg (by linarith)]; exact key hx hy h
  · have hm : Real.sqrt x ≤ Real.sqrt y := Real.sqrt_le_sqrt h
    rw [abs_of_nonpos (by linarith),abs_of_nonpos (by linarith),neg_sub,neg_sub]; exact key hy hx h

/-- `|e^{i\arccos c}-e^{i\arccos c'}|≤|c-c'|+\sqrt{2|c-c'|}` on `[-1,1]`. -/
theorem arccos_chord {c c' : ℝ} (h1 : -1 ≤ c) (h2 : c ≤ 1) (h1' : -1 ≤ c') (h2' : c' ≤ 1) :
    ‖fourier 1 (Real.arccos c : WaveCircle)-fourier 1 (Real.arccos c' : WaveCircle)‖ ≤
      abs (c-c')+Real.sqrt (2*abs (c-c')) := by
  rw [fourier_arccos h1 h2,fourier_arccos h1' h2']
  have e : (c:ℂ)+Real.sqrt (1-c^2)*Complex.I-((c':ℂ)+Real.sqrt (1-c'^2)*Complex.I)=
      ((c-c':ℝ):ℂ)+((Real.sqrt (1-c^2)-Real.sqrt (1-c'^2) : ℝ):ℂ)*Complex.I := by push_cast; ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add (le_of_eq (by rw [Complex.norm_real,Real.norm_eq_abs])) ?_)
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  refine (sqrt_sub_le (by nlinarith) (by nlinarith)).trans (Real.sqrt_le_sqrt ?_)
  rw [show 1-c^2-(1-c'^2)=(c'-c)*(c'+c) by ring,abs_mul,abs_sub_comm]
  have : abs (c'+c) ≤ 2 := by rw [abs_le]; constructor <;> linarith
  nlinarith [abs_nonneg (c-c')]

/-- The height bound `W=\sqrt{ν^2+12}` of the frequency. -/
def Wν (ν : ℝ) : ℝ := Real.sqrt (ν^2+12)

theorem one_le_W : 1 ≤ Wν ν := by
  unfold Wν; rw [show (1:ℝ)=Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ν])

theorem cosR_lip (x y : WaveCircle) : abs (cosR x-cosR y) ≤ ‖fourier 1 x-fourier 1 y‖ := by
  unfold cosR; rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _

/-- The deviation `δ=|ξ-ξ'|+|e^{ik_2}-e^{ik_2'}|+|e^{ik_3}-e^{ik_3'}|`. -/
def dev (ξ ξ' : ℝ) (k2 k3 k2' k3' : WaveCircle) : ℝ :=
  abs (ξ-ξ')+‖fourier 1 k2-fourier 1 k2'‖+‖fourier 1 k3-fourier 1 k3'‖

theorem dev_nonneg (ξ ξ' : ℝ) (k2 k3 k2' k3' : WaveCircle) : 0 ≤ dev ξ ξ' k2 k3 k2' k3' := by
  unfold dev; positivity

theorem cN_lip {ξ ξ' : ℝ} (h : 0 ≤ ξ) (h' : 0 ≤ ξ') (hW : ξ ≤ Wν ν) (hW' : ξ' ≤ Wν ν) (k2 k3 k2' k3' : WaveCircle) :
    abs (cN ν ξ k2 k3-cN ν ξ' k2' k3') ≤ Wν ν*dev ξ ξ' k2 k3 k2' k3' := by
  unfold cN
  refine (clip_lip _ _).trans ?_
  have a2 := cosR_lip k2 k2'; have a3 := cosR_lip k3 k3'
  have hq : abs (ξ^2-ξ'^2) ≤ 2*Wν ν*abs (ξ-ξ') := by
    rw [show ξ^2-ξ'^2=(ξ-ξ')*(ξ+ξ') by ring,abs_mul,abs_of_nonneg (by linarith : 0 ≤ ξ+ξ')]
    nlinarith [abs_nonneg (ξ-ξ')]
  have e : (ν^2+6-2*cosR k2-2*cosR k3-ξ^2)/2-(ν^2+6-2*cosR k2'-2*cosR k3'-ξ'^2)/2=
      -(cosR k2-cosR k2')-(cosR k3-cosR k3')-(ξ^2-ξ'^2)/2 := by ring
  rw [e]
  have W1 := one_le_W (ν:=ν)
  unfold dev
  have n2 := norm_nonneg (fourier 1 k2-fourier 1 k2'); have n3 := norm_nonneg (fourier 1 k3-fourier 1 k3')
  calc abs (-(cosR k2-cosR k2')-(cosR k3-cosR k3')-(ξ^2-ξ'^2)/2)
      ≤ abs (cosR k2-cosR k2')+abs (cosR k3-cosR k3')+abs (ξ^2-ξ'^2)/2 := by
        have := abs_sub (-(cosR k2-cosR k2')-(cosR k3-cosR k3')) ((ξ^2-ξ'^2)/2)
        have := abs_sub (-(cosR k2-cosR k2')) (cosR k3-cosR k3')
        rw [abs_neg] at this
        rw [abs_div,abs_two] at *
        linarith
    _ ≤ _ := by nlinarith [abs_nonneg (ξ-ξ')]

/-- The `½`-Hölder constant of `G_s`. -/
def gLip (ν T : ℝ) : ℝ := dLip ν T*((Wν ν+1)*Real.sqrt (2*Wν ν+4)+Real.sqrt (2*Wν ν))

theorem dLip_nonneg (p : 0<ν) {T : ℝ} (hT : 0 ≤ T) : 0 ≤ dLip ν T := by
  unfold dLip legLip; positivity

/-- **`G_s` is `½`-Hölder in `(ξ,k_⊥)` on `0≤ξ≤W`**, including where the normal group
velocity vanishes, with constant `C(1+T)^2`. -/
theorem Gs_holder (p : 0<ν) {T : ℝ} (hT : 0 ≤ T) (s : Bool) {ξ ξ' : ℝ} (h : 0 ≤ ξ) (h' : 0 ≤ ξ')
    (hW : ξ ≤ Wν ν) (hW' : ξ' ≤ Wν ν) (k2 k3 k2' k3' : WaveCircle) :
    ‖Gs ν T s ξ k2 k3-Gs ν T s ξ' k2' k3'‖ ≤ gLip ν T*Real.sqrt (dev ξ ξ' k2 k3 k2' k3') := by
  unfold Gs
  refine (dT_lip p hT s _ _).trans ?_
  set δ := dev ξ ξ' k2 k3 k2' k3'
  have δ0 : 0 ≤ δ := dev_nonneg _ _ _ _ _ _
  have W1 := one_le_W (ν:=ν)
  have hc : abs (cN ν ξ k2 k3-cN ν ξ' k2' k3') ≤ Wν ν*δ := cN_lip (ν:=ν) h h' hW hW' k2 k3 k2' k3'
  have hd : δ=abs (ξ-ξ')+‖fourier 1 k2-fourier 1 k2'‖+‖fourier 1 k3-fourier 1 k3'‖ := rfl
  have m := clip_mem ((ν^2+6-2*cosR k2-2*cosR k3-ξ^2)/2)
  have m' := clip_mem ((ν^2+6-2*cosR k2'-2*cosR k3'-ξ'^2)/2)
  have ha := arccos_chord m.1 m.2 m'.1 m'.2
  have hδ : δ ≤ 2*Wν ν+4 := by
    have n2 : ‖fourier 1 k2-fourier 1 k2'‖ ≤ 2 := (norm_sub_le _ _).trans (by
      rw [show ‖(fourier 1 k2 : ℂ)‖=1 from Circle.norm_coe _,show ‖(fourier 1 k2' : ℂ)‖=1 from Circle.norm_coe _]; norm_num)
    have n3 : ‖fourier 1 k3-fourier 1 k3'‖ ≤ 2 := (norm_sub_le _ _).trans (by
      rw [show ‖(fourier 1 k3 : ℂ)‖=1 from Circle.norm_coe _,show ‖(fourier 1 k3' : ℂ)‖=1 from Circle.norm_coe _]; norm_num)
    have : abs (ξ-ξ') ≤ 2*Wν ν := by rw [abs_le]; constructor <;> linarith
    show abs (ξ-ξ')+‖fourier 1 k2-fourier 1 k2'‖+‖fourier 1 k3-fourier 1 k3'‖ ≤ _
    linarith
  have hs := Real.sq_sqrt δ0
  have sδ := Real.sqrt_nonneg δ
  have lin : δ ≤ Real.sqrt (2*Wν ν+4)*Real.sqrt δ := by
    have : Real.sqrt δ ≤ Real.sqrt (2*Wν ν+4) := Real.sqrt_le_sqrt hδ
    nlinarith
  have hcs : chordSum (aN ν ξ k2 k3,k2,k3) (aN ν ξ' k2' k3',k2',k3') ≤
      (Wν ν+1)*δ+Real.sqrt (2*Wν ν)*Real.sqrt δ := by
    unfold chordSum aN
    simp only
    have s2 : Real.sqrt (2*abs (cN ν ξ k2 k3-cN ν ξ' k2' k3')) ≤ Real.sqrt (2*Wν ν)*Real.sqrt δ := by
      rw [← Real.sqrt_mul (by linarith)]; exact Real.sqrt_le_sqrt (by linarith)
    unfold cN at hc s2 ⊢
    have := abs_nonneg (ξ-ξ')
    have : Wν ν*δ+δ=(Wν ν+1)*δ := by ring
    linarith
  have d0 := dLip_nonneg p hT (ν:=ν)
  unfold gLip
  have : (Wν ν+1)*δ+Real.sqrt (2*Wν ν)*Real.sqrt δ ≤
      ((Wν ν+1)*Real.sqrt (2*Wν ν+4)+Real.sqrt (2*Wν ν))*Real.sqrt δ := by nlinarith
  calc dLip ν T*chordSum _ _ ≤ dLip ν T*((Wν ν+1)*δ+Real.sqrt (2*Wν ν)*Real.sqrt δ) :=
        mul_le_mul_of_nonneg_left hcs d0
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left this d0

end

end SlabHeat3D.EulerSum
