import SlabHeat3D.M4GrFourier

/-!
# M4: le:gr-fourier — extension and cutoff

Proof of le:gr-fourier: "Extend it constantly from the nearest endpoint on each
side, multiply by a fixed even cutoff vanishing near zero and near the seam of a
period-`16` box". Here the box is `[-2W,2W]` (period `4W`, `W=\\sqrt{ν^2+12}`; the
paper's `16` is for `ν=1`, where `4W=4\\sqrt{13}<16`), and the cutoff is
piecewise linear, equal to `1` on `ν≤|ξ|≤W` and `0` on `|ξ|≤ν/2` and `|ξ|≥2W`.
-/

namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Real
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped ComplexConjugate
variable {ν : ℝ}

/-- The bound of `d_s^T` (uniform in `k,s`; polynomial in `T`). -/
def dB (ν T : ℝ) : ℝ := 3*(1/ν^2)^3/ν+3*T*(1/ν^2)^3

theorem dT_bound (p : 0<ν) {T : ℝ} (hT : 0 ≤ T) (k : SlabWave) (s : Bool) : ‖dT ν T k s‖ ≤ dB ν T := by
  unfold dT dB
  have a := omega_ge p k
  have a0 : 0<om ν k := p.trans_le a
  have hs : ‖(waveSign s:ℂ)‖=1 := by cases s <;> simp [waveSign]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_div,norm_mul,norm_mul,norm_mul,hs,Complex.norm_I,norm_neg,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos a0]
    have hb := h_bound p 0 k
    have : ‖(3:ℂ)‖=3 := by simp
    rw [this,div_le_div_iff₀ a0 p]
    have : ‖h205 ν 0 k‖*ν ≤ (1/ν^2)^3*om ν k := by
      calc ‖h205 ν 0 k‖*ν ≤ (1/ν^2)^3*ν := mul_le_mul_of_nonneg_right hb p.le
        _ ≤ _ := mul_le_mul_of_nonneg_left a (by positivity)
    nlinarith
  · rw [norm_mul]
    have : ‖(3:ℂ)‖=3 := by simp
    rw [this,mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hpt : ∀ t ∈ Set.uIoc 0 T,‖h205 ν t k*Complex.exp (lineRate (om ν k) s*t)‖ ≤ (1/ν^2)^3 := by
      intro t _
      have hu : ‖Complex.exp (lineRate (om ν k) s*t)‖=1 := by
        have : lineRate (om ν k) s*t=Complex.I*((-(waveSign s*om ν k*t) : ℝ):ℂ) := by unfold lineRate; push_cast; ring
        rw [this,Complex.norm_exp_I_mul_ofReal]
      rw [norm_mul,hu,mul_one]; exact h_bound p t k
    have := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [sub_zero,abs_of_nonneg hT] at this
    linarith

theorem dB_nonneg (p : 0<ν) {T : ℝ} (hT : 0 ≤ T) : 0 ≤ dB ν T := by unfold dB; positivity

/-- `min 1 (max 0 x)`. -/
def unit01 (x : ℝ) : ℝ := min 1 (max 0 x)

theorem unit01_mem (x : ℝ) : 0 ≤ unit01 x ∧ unit01 x ≤ 1 := by
  unfold unit01; exact ⟨le_min (by norm_num) (le_max_left _ _),min_le_left _ _⟩

theorem unit01_lip (x y : ℝ) : abs (unit01 x-unit01 y) ≤ abs (x-y) := by
  unfold unit01
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  simp only [sub_self,abs_zero]
  exact max_le (abs_nonneg _) (abs_max_sub_max_le_abs _ _ _ |>.trans_eq' (by rw [max_comm 0,max_comm 0]))

theorem unit01_of_nonpos {x : ℝ} (h : x ≤ 0) : unit01 x=0 := by
  unfold unit01; rw [max_eq_left h]; simp

/-- **The cutoff** `χ(ξ)`. -/
def grCut (ν ξ : ℝ) : ℝ := unit01 ((2*abs ξ-ν)/ν)*unit01 ((2*Wν ν-abs ξ)/Wν ν)

theorem cut_mem (ξ : ℝ) : 0 ≤ grCut ν ξ ∧ grCut ν ξ ≤ 1 := by
  unfold grCut
  have a := unit01_mem ((2*abs ξ-ν)/ν); have b := unit01_mem ((2*Wν ν-abs ξ)/Wν ν)
  exact ⟨mul_nonneg a.1 b.1,by nlinarith⟩

theorem cut_neg (ξ : ℝ) : grCut ν (-ξ)=grCut ν ξ := by unfold grCut; rw [abs_neg]

theorem cut_zero (p : 0<ν) : grCut ν 0=0 := by
  unfold grCut unit01; simp only [abs_zero,mul_zero,zero_sub]
  rw [max_eq_left (by rw [neg_div,div_self p.ne']; norm_num)]; simp

theorem cut_seam (ξ : ℝ) (h : 2*Wν ν ≤ abs ξ) : grCut ν ξ=0 := by
  unfold grCut
  have W1 := one_le_W (ν:=ν)
  rw [unit01_of_nonpos (x:=(2*Wν ν-abs ξ)/Wν ν) (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)),mul_zero]

theorem cut_one (p : 0<ν) {ξ : ℝ} (h1 : ν ≤ abs ξ) (h2 : abs ξ ≤ Wν ν) : grCut ν ξ=1 := by
  unfold grCut unit01
  have W1 := one_le_W (ν:=ν)
  rw [max_eq_right (div_nonneg (by linarith) p.le),max_eq_right (div_nonneg (by linarith) (by linarith)),
    min_eq_left ((one_le_div p).2 (by linarith)),min_eq_left ((one_le_div (by linarith)).2 (by linarith))]
  norm_num

/-- The Lipschitz constant of the cutoff. -/
def cutLip (ν : ℝ) : ℝ := 2/ν+1/Wν ν

theorem cut_lip (p : 0<ν) (ξ ξ' : ℝ) : abs (grCut ν ξ-grCut ν ξ') ≤ cutLip ν*abs (ξ-ξ') := by
  unfold grCut cutLip
  have W1 := one_le_W (ν:=ν)
  set a := unit01 ((2*abs ξ-ν)/ν); set a' := unit01 ((2*abs ξ'-ν)/ν)
  set b := unit01 ((2*Wν ν-abs ξ)/Wν ν); set b' := unit01 ((2*Wν ν-abs ξ')/Wν ν)
  have ma := unit01_mem ((2*abs ξ-ν)/ν); have mb' := unit01_mem ((2*Wν ν-abs ξ')/Wν ν)
  have hab := abs_abs_sub_abs_le_abs_sub ξ ξ'
  have la : abs (a-a') ≤ 2/ν*abs (ξ-ξ') := by
    refine (unit01_lip _ _).trans ?_
    rw [← sub_div,abs_div,abs_of_pos p,div_le_iff₀ p,show 2*abs ξ-ν-(2*abs ξ'-ν)=2*(abs ξ-abs ξ') by ring,
      abs_mul,abs_two]
    have : 2/ν*abs (ξ-ξ')*ν=2*abs (ξ-ξ') := by field_simp
    rw [this]; linarith
  have lb : abs (b-b') ≤ 1/Wν ν*abs (ξ-ξ') := by
    refine (unit01_lip _ _).trans ?_
    have e : (2*Wν ν-abs ξ)/Wν ν-(2*Wν ν-abs ξ')/Wν ν=1/Wν ν*(abs ξ'-abs ξ) := by field_simp; ring
    rw [e,abs_mul,abs_of_pos (by positivity : 0<1/Wν ν),abs_sub_comm]
    exact mul_le_mul_of_nonneg_left hab (by positivity)
  have e : a*b-a'*b'=(a-a')*b'+a*(b-b') := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg mb'.1,abs_of_nonneg ma.1]
  have := abs_nonneg (a-a'); have := abs_nonneg (b-b')
  have h1 : abs (a-a')*b' ≤ 2/ν*abs (ξ-ξ') := by nlinarith
  have h2 : a*abs (b-b') ≤ 1/Wν ν*abs (ξ-ξ') := by nlinarith
  linarith

/-- Constant extension from the nearest endpoint of `[ν,W]`. -/
def clampW (ν ξ : ℝ) : ℝ := max ν (min (Wν ν) ξ)

theorem clampW_mem (p : 0<ν) (ξ : ℝ) : 0 ≤ clampW ν ξ ∧ clampW ν ξ ≤ Wν ν := by
  unfold clampW
  have W1 := one_le_W (ν:=ν)
  have hW : ν ≤ Wν ν := (le_abs_self ν).trans (Real.abs_le_sqrt (by nlinarith))
  exact ⟨le_max_of_le_left p.le,max_le hW (min_le_left _ _)⟩

theorem clampW_lip (ξ ξ' : ℝ) : abs (clampW ν ξ-clampW ν ξ') ≤ abs (ξ-ξ') := by
  unfold clampW
  rw [max_comm ν,max_comm ν]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  simp

theorem clampW_id (p : 0<ν) {ξ : ℝ} (h1 : ν ≤ ξ) (h2 : ξ ≤ Wν ν) : clampW ν ξ=ξ := by
  unfold clampW; rw [min_eq_right h2,max_eq_right h1]

/-- **The extended, grCut-off symbol on the line** `g(ξ,k_⊥)`, `s=sign ξ`. -/
def gx (ν T ξ : ℝ) (k2 k3 : WaveCircle) : ℂ :=
  if 0 ≤ ξ then (grCut ν ξ:ℂ)*Gs ν T true (clampW ν ξ) k2 k3
  else (grCut ν ξ:ℂ)*Gs ν T false (clampW ν (-ξ)) k2 k3

theorem dev_mono {a a' ξ ξ' : ℝ} (h : abs (a-a') ≤ abs (ξ-ξ')) (k2 k3 k2' k3' : WaveCircle) :
    dev a a' k2 k3 k2' k3' ≤ dev ξ ξ' k2 k3 k2' k3' := by unfold dev; linarith

theorem le_sqrt_of_le_one {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : x ≤ Real.sqrt x := by
  calc x=Real.sqrt (x^2) := (Real.sqrt_sq h0).symm
    _ ≤ Real.sqrt x := Real.sqrt_le_sqrt (by nlinarith)

/-- Multiplying a bounded `½`-Hölder function by the cutoff. -/
theorem cut_mul_holder (p : 0<ν) {Φ : ℝ → WaveCircle → WaveCircle → ℂ} {B M : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ ξ k2 k3,‖Φ ξ k2 k3‖ ≤ B)
    (hH : ∀ ξ ξ' k2 k3 k2' k3',‖Φ ξ k2 k3-Φ ξ' k2' k3'‖ ≤ M*Real.sqrt (dev ξ ξ' k2 k3 k2' k3'))
    (ξ ξ' : ℝ) (k2 k3 k2' k3' : WaveCircle) :
    ‖(grCut ν ξ:ℂ)*Φ ξ k2 k3-(grCut ν ξ':ℂ)*Φ ξ' k2' k3'‖ ≤
      (B*Real.sqrt (cutLip ν)+M)*Real.sqrt (dev ξ ξ' k2 k3 k2' k3') := by
  have c := cut_mem (ν:=ν) ξ; have c' := cut_mem (ν:=ν) ξ'
  have e : (grCut ν ξ:ℂ)*Φ ξ k2 k3-(grCut ν ξ':ℂ)*Φ ξ' k2' k3'=
      ((grCut ν ξ-grCut ν ξ' : ℝ):ℂ)*Φ ξ k2 k3+(grCut ν ξ':ℂ)*(Φ ξ k2 k3-Φ ξ' k2' k3') := by push_cast; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg c'.1]
  have d0 := dev_nonneg ξ ξ' k2 k3 k2' k3'
  have hc1 : abs (grCut ν ξ-grCut ν ξ') ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hc : abs (grCut ν ξ-grCut ν ξ') ≤ Real.sqrt (cutLip ν)*Real.sqrt (dev ξ ξ' k2 k3 k2' k3') := by
    refine (le_sqrt_of_le_one (abs_nonneg _) hc1).trans ?_
    rw [← Real.sqrt_mul (by unfold cutLip; have := one_le_W (ν:=ν); positivity)]
    apply Real.sqrt_le_sqrt
    refine (cut_lip p ξ ξ').trans (mul_le_mul_of_nonneg_left ?_ (by unfold cutLip; have := one_le_W (ν:=ν); positivity))
    unfold dev; have := norm_nonneg (fourier 1 k2-fourier 1 k2'); have := norm_nonneg (fourier 1 k3-fourier 1 k3')
    linarith
  have h1 := hB ξ k2 k3
  have h2 := hH ξ ξ' k2 k3 k2' k3'
  have sq := Real.sqrt_nonneg (dev ξ ξ' k2 k3 k2' k3')
  have sc := Real.sqrt_nonneg (cutLip ν)
  have hM : 0 ≤ M*Real.sqrt (dev ξ ξ' k2 k3 k2' k3') := (norm_nonneg _).trans h2
  calc abs (grCut ν ξ-grCut ν ξ')*‖Φ ξ k2 k3‖+grCut ν ξ'*‖Φ ξ k2 k3-Φ ξ' k2' k3'‖
      ≤ (Real.sqrt (cutLip ν)*Real.sqrt (dev ξ ξ' k2 k3 k2' k3'))*B+1*(M*Real.sqrt (dev ξ ξ' k2 k3 k2' k3')) :=
        add_le_add (mul_le_mul hc h1 (norm_nonneg _) (by positivity)) (mul_le_mul c'.2 h2 (norm_nonneg _) (by norm_num))
    _ = _ := by ring

theorem gLip_nonneg (p : 0<ν) {T : ℝ} (hT : 0 ≤ T) : 0 ≤ gLip ν T := by
  unfold gLip
  have := one_le_W (ν:=ν)
  exact mul_nonneg (dLip_nonneg p hT) (add_nonneg (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))

/-- The positive branch `G_+(clamp ξ)` and the negative branch `G_-(clamp(-ξ))`. -/
def Φp (ν T ξ : ℝ) (k2 k3 : WaveCircle) : ℂ := Gs ν T true (clampW ν ξ) k2 k3
def Φm (ν T ξ : ℝ) (k2 k3 : WaveCircle) : ℂ := Gs ν T false (clampW ν (-ξ)) k2 k3

theorem Φp_holder (p : 0<ν) {T : ℝ} (hT : 0 ≤ T) (ξ ξ' : ℝ) (k2 k3 k2' k3' : WaveCircle) :
    ‖Φp ν T ξ k2 k3-Φp ν T ξ' k2' k3'‖ ≤ gLip ν T*Real.sqrt (dev ξ ξ' k2 k3 k2' k3') := by
  have m := clampW_mem p ξ; have m' := clampW_mem p ξ'
  refine (Gs_holder p hT true m.1 m'.1 m.2 m'.2 k2 k3 k2' k3').trans ?_
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (dev_mono (clampW_lip ξ ξ') _ _ _ _)) ?_
  exact gLip_nonneg p hT

theorem Φm_holder (p : 0<ν) {T : ℝ} (hT : 0 ≤ T) (ξ ξ' : ℝ) (k2 k3 k2' k3' : WaveCircle) :
    ‖Φm ν T ξ k2 k3-Φm ν T ξ' k2' k3'‖ ≤ gLip ν T*Real.sqrt (dev ξ ξ' k2 k3 k2' k3') := by
  have m := clampW_mem p (-ξ); have m' := clampW_mem p (-ξ')
  refine (Gs_holder p hT false m.1 m'.1 m.2 m'.2 k2 k3 k2' k3').trans ?_
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (dev_mono ?_ _ _ _ _)) ?_
  · refine (clampW_lip _ _).trans (le_of_eq ?_); rw [← abs_neg]; ring_nf
  · exact gLip_nonneg p hT

/-- The Hölder constant of `g`. -/
def gxL (ν T : ℝ) : ℝ := Real.sqrt 2*(dB ν T*Real.sqrt (cutLip ν)+gLip ν T)

theorem gxL_nonneg (p : 0<ν) {T : ℝ} (hT : 0 ≤ T) : 0 ≤ gxL ν T := by
  unfold gxL
  exact mul_nonneg (by positivity) (add_nonneg (mul_nonneg (dB_nonneg p hT) (by positivity)) (gLip_nonneg p hT))

/-- **`g` is `½`-Hölder on the whole line** with constant `C(1+T)^2`. -/
theorem gx_holder (p : 0<ν) {T : ℝ} (hT : 0 ≤ T) (ξ ξ' : ℝ) (k2 k3 k2' k3' : WaveCircle) :
    ‖gx ν T ξ k2 k3-gx ν T ξ' k2' k3'‖ ≤ gxL ν T*Real.sqrt (dev ξ ξ' k2 k3 k2' k3') := by
  have B0 := dB_nonneg p hT (ν:=ν)
  have Hp := cut_mul_holder p B0 (fun ξ k2 k3 => dT_bound p hT _ true) (Φp_holder p hT)
  have Hm := cut_mul_holder p B0 (fun ξ k2 k3 => dT_bound p hT _ false) (Φm_holder p hT)
  set L := dB ν T*Real.sqrt (cutLip ν)+gLip ν T
  have L0 : 0 ≤ L := add_nonneg (mul_nonneg B0 (by positivity)) (gLip_nonneg p hT)
  have s2 : 1 ≤ Real.sqrt 2 := by rw [show (1:ℝ)=Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have sd := Real.sqrt_nonneg (dev ξ ξ' k2 k3 k2' k3')
  have c0 : (grCut ν 0:ℂ)=0 := by rw [cut_zero p]; simp
  have dz : ∀ x : ℝ,∀ k2 k3 : WaveCircle,dev x 0 k2 k3 k2 k3=abs x := fun x k2 k3 => by unfold dev; simp
  -- one side against zero
  have side : ∀ {x y : ℝ},0 ≤ x → y < 0 → ∀ k2 k3 k2' k3' : WaveCircle,
      ‖(grCut ν x:ℂ)*Φp ν T x k2 k3-(grCut ν y:ℂ)*Φm ν T y k2' k3'‖ ≤ Real.sqrt 2*L*Real.sqrt (dev x y k2 k3 k2' k3') := by
    intro x y hx hy k2 k3 k2' k3'
    have a1 := Hp x 0 k2 k3 k2 k3
    have a2 := Hm y 0 k2' k3' k2' k3'
    rw [c0,zero_mul,sub_zero,dz] at a1 a2
    refine (norm_sub_le _ _).trans ?_
    have hs : Real.sqrt (abs x)+Real.sqrt (abs y) ≤ Real.sqrt 2*Real.sqrt (abs (x-y)) := by
      rw [← Real.sqrt_mul (by norm_num)]
      have e : abs (x-y)=abs x+abs y := by
        rw [abs_of_nonneg hx,abs_of_neg hy,abs_of_pos (by linarith)]; ring
      rw [e]
      have q1 := Real.sq_sqrt (abs_nonneg x); have q2 := Real.sq_sqrt (abs_nonneg y)
      have r1 := Real.sqrt_nonneg (abs x); have r2 := Real.sqrt_nonneg (abs y)
      rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (abs x)+Real.sqrt (abs y))]
      apply Real.sqrt_le_sqrt; nlinarith [sq_nonneg (Real.sqrt (abs x)-Real.sqrt (abs y))]
    have n2 := norm_nonneg (fourier 1 k2-fourier 1 k2')
    have n3 := norm_nonneg (fourier 1 k3-fourier 1 k3')
    have hd : Real.sqrt (abs (x-y)) ≤ Real.sqrt (dev x y k2 k3 k2' k3') := by
      apply Real.sqrt_le_sqrt; unfold dev; linarith
    calc _ ≤ L*Real.sqrt (abs x)+L*Real.sqrt (abs y) := add_le_add a1 a2
      _ = L*(Real.sqrt (abs x)+Real.sqrt (abs y)) := by ring
      _ ≤ L*(Real.sqrt 2*Real.sqrt (dev x y k2 k3 k2' k3')) :=
          mul_le_mul_of_nonneg_left (hs.trans (mul_le_mul_of_nonneg_left hd (by positivity))) L0
      _ = _ := by ring
  unfold gx gxL
  show ‖(if 0 ≤ ξ then (grCut ν ξ:ℂ)*Φp ν T ξ k2 k3 else (grCut ν ξ:ℂ)*Φm ν T ξ k2 k3)-
    (if 0 ≤ ξ' then (grCut ν ξ':ℂ)*Φp ν T ξ' k2' k3' else (grCut ν ξ':ℂ)*Φm ν T ξ' k2' k3')‖ ≤ Real.sqrt 2*L*_
  by_cases h : 0 ≤ ξ <;> by_cases h' : 0 ≤ ξ' <;> simp only [h,h',if_true,if_false]
  · exact (Hp _ _ _ _ _ _).trans (mul_le_mul_of_nonneg_right (by nlinarith) sd)
  · exact side h (lt_of_not_ge h') _ _ _ _
  · rw [norm_sub_rev]
    have := side h' (lt_of_not_ge h) k2' k3' k2 k3
    have e : dev ξ' ξ k2' k3' k2 k3=dev ξ ξ' k2 k3 k2' k3' := by
      unfold dev; rw [abs_sub_comm,norm_sub_rev (fourier 1 k2'),norm_sub_rev (fourier 1 k3')]
    rwa [e] at this
  · exact (Hm _ _ _ _ _ _).trans (mul_le_mul_of_nonneg_right (by nlinarith) sd)

theorem om_le_W (p : 0<ν) (k : SlabWave) : om ν k ≤ Wν ν := by
  have e := omega_sq p k
  have h (x : WaveCircle) : -1 ≤ (fourier 1 x).re := (cosR_mem x).1
  have : om ν k^2 ≤ ν^2+12 := by simp only [om] at *; rw [e]; nlinarith [h k.1,h k.2.1,h k.2.2]
  exact (le_abs_self _).trans (Real.abs_le_sqrt this)

/-- **The extension recovers the symbol**: `g(sΩ(k),k_⊥)=d_s^T(k)`. -/
theorem gx_rep (p : 0<ν) (T : ℝ) (s : Bool) (k : SlabWave) :
    gx ν T (waveSign s*om ν k) k.2.1 k.2.2=dT ν T k s := by
  have a := omega_ge p k; have b := om_le_W p k
  have a0 : 0<om ν k := p.trans_le a
  unfold gx
  cases s
  · have hn : ¬ (0 ≤ waveSign false*om ν k) := by simp [waveSign]; exact a0
    rw [if_neg hn]
    have : -(waveSign false*om ν k)=om ν k := by simp [waveSign]
    rw [this,clampW_id p a b,cut_one p (by simp [waveSign,abs_of_pos a0]; exact a) (by simp [waveSign,abs_of_pos a0]; exact b),
      Complex.ofReal_one,one_mul,Gs_rep p]
  · have hn : 0 ≤ waveSign true*om ν k := by simp [waveSign]; exact a0.le
    rw [if_pos hn]
    have : waveSign true*om ν k=om ν k := by simp [waveSign]
    rw [this,clampW_id p a b,cut_one p (by rw [abs_of_pos a0]; exact a) (by rw [abs_of_pos a0]; exact b),
      Complex.ofReal_one,one_mul,Gs_rep p]

theorem gx_seam (p : 0<ν) (T : ℝ) {ξ : ℝ} (h : 2*Wν ν ≤ abs ξ) (k2 k3 : WaveCircle) : gx ν T ξ k2 k3=0 := by
  unfold gx; rw [cut_seam ξ h]; simp

/-- **Conjugation symmetry** `g(-ξ,k_⊥)=\overline{g(ξ,k_⊥)}`. -/
theorem gx_neg (p : 0<ν) (T ξ : ℝ) (k2 k3 : WaveCircle) : gx ν T (-ξ) k2 k3=conj (gx ν T ξ k2 k3) := by
  unfold gx
  rcases lt_trichotomy ξ 0 with h|h|h
  · rw [if_pos (by linarith),if_neg (by linarith),cut_neg,map_mul,Complex.conj_ofReal]
    congr 1
    unfold Gs; rw [show true=!false from rfl,dT_conj p]
  · subst h; simp [cut_zero p]
  · rw [if_neg (by linarith),if_pos h.le,cut_neg,map_mul,Complex.conj_ofReal,neg_neg]
    congr 1
    unfold Gs; rw [show false=!true from rfl,dT_conj p]

theorem cosR_neg (x : WaveCircle) : cosR (-x)=cosR x := fourier_neg_re1 x

theorem gx_refl2 (p : 0<ν) (T ξ : ℝ) (k2 k3 : WaveCircle) : gx ν T ξ (-k2) k3=gx ν T ξ k2 k3 := by
  have e : ∀ s η,Gs ν T s η (-k2) k3=Gs ν T s η k2 k3 := by
    intro s η
    unfold Gs aN cN
    rw [cosR_neg]
    exact dT_refl2 p T (_,k2,k3) s
  unfold gx; rw [e,e]

theorem gx_refl3 (p : 0<ν) (T ξ : ℝ) (k2 k3 : WaveCircle) : gx ν T ξ k2 (-k3)=gx ν T ξ k2 k3 := by
  have e : ∀ s η,Gs ν T s η k2 (-k3)=Gs ν T s η k2 k3 := by
    intro s η
    unfold Gs aN cN
    rw [cosR_neg]
    exact dT_refl3 p T (_,k2,k3) s
  unfold gx; rw [e,e]

theorem gx_bound (p : 0<ν) {T : ℝ} (hT : 0 ≤ T) (ξ : ℝ) (k2 k3 : WaveCircle) : ‖gx ν T ξ k2 k3‖ ≤ dB ν T := by
  have c := cut_mem (ν:=ν) ξ
  unfold gx
  split_ifs <;>
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg c.1]
    unfold Gs
    exact (mul_le_mul c.2 (dT_bound p hT _ _) (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)

end

end SlabHeat3D.EulerSum
