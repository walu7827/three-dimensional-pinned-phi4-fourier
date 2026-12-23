import SlabHeat3D.M4GrFourierExt

/-!
# M4: le:gr-fourier — the function on the torus

The period-`4W` box `[-2W,2W)` is rescaled to the wave circle `[-π,π)`:
`F(x)=g(2Wα/π,x_2,x_3)` with `α∈[-π,π)` the representative of `x_1`. Because
`g` vanishes at the seam `ξ=±2W`, `F` is `½`-Hölder in the chord metric of the
torus: `|F(x)-F(y)|≤K(∑_i|e^{ix_i}-e^{iy_i}|^2)^{1/4}`, the hypothesis of the
product Fejér estimate `fejer_holder`.
-/

namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Real
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped ComplexConjugate
variable {ν : ℝ}

instance m4TwoPiPos : Fact (0<2*π) := ⟨by positivity⟩

/-- The representative in `[-π,π)`. -/
def repr (x : WaveCircle) : ℝ := (AddCircle.equivIco (2*π) (-π) x : ℝ)

theorem repr_mem (x : WaveCircle) : -π ≤ repr x ∧ repr x < π := by
  have := (AddCircle.equivIco (2*π) (-π) x).2
  unfold repr; constructor
  · exact this.1
  · have := this.2; linarith

theorem coe_repr (x : WaveCircle) : ((repr x : ℝ) : WaveCircle)=x := by
  unfold repr
  have h := (AddCircle.equivIco (2*π) (-π)).symm_apply_apply x
  rwa [AddCircle.equivIco,QuotientAddGroup.equivIcoMod_symm_apply] at h

theorem repr_coe {a : ℝ} (h1 : -π ≤ a) (h2 : a < π) : repr (a : WaveCircle)=a := by
  unfold repr
  rw [AddCircle.equivIco_coe_eq ⟨h1,by linarith⟩]

theorem fourier_coe_exp (a : ℝ) : fourier 1 (a : WaveCircle)=Complex.exp (Complex.I*a) := by
  rw [fourier_coe_apply]; congr 1; push_cast; field_simp

theorem chord_eq (a b : ℝ) : ‖fourier 1 (a : WaveCircle)-fourier 1 (b : WaveCircle)‖=abs (2*Real.sin ((a-b)/2)) := by
  rw [fourier_coe_exp,fourier_coe_exp]
  have : Complex.exp (Complex.I*a)-Complex.exp (Complex.I*b)=
      Complex.exp (Complex.I*b)*(Complex.exp (Complex.I*((a-b:ℝ):ℂ))-1) := by
    rw [mul_sub,← Complex.exp_add,mul_one]; congr 2; push_cast; ring
  rw [this,norm_mul,Complex.norm_exp_I_mul_ofReal,one_mul,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs]

/-- **Jordan**: the chord is at least `2/π` times the arc. -/
theorem chord_ge {a b : ℝ} (h : abs (a-b) ≤ π) :
    2/π*abs (a-b) ≤ ‖fourier 1 (a : WaveCircle)-fourier 1 (b : WaveCircle)‖ := by
  rw [chord_eq]
  have key : ∀ x : ℝ,0 ≤ x → x ≤ π/2 → 2/π*x ≤ Real.sin x := fun x a b => Real.mul_le_sin a b
  rw [abs_mul,abs_two]
  rcases le_total 0 (a-b) with hab|hab
  · have := key ((a-b)/2) (by linarith) (by rw [abs_of_nonneg hab] at h; linarith)
    have p0 : 0 ≤ 2/π*((a-b)/2) := mul_nonneg (by positivity) (by linarith)
    rw [abs_of_nonneg hab,abs_of_nonneg (by linarith)]
    linarith
  · have := key ((b-a)/2) (by linarith) (by rw [abs_of_nonpos hab] at h; linarith)
    have p0 : 0 ≤ 2/π*((b-a)/2) := mul_nonneg (by positivity) (by linarith)
    rw [abs_of_nonpos hab,show (a-b)/2=-((b-a)/2) by ring,Real.sin_neg,abs_neg,abs_of_nonneg (by linarith)]
    linarith

/-- **The function on the torus.** -/
def Fx (ν T : ℝ) (x : SlabWave) : ℂ := gx ν T (2*Wν ν/π*repr x.1) x.2.1 x.2.2

theorem chord_le_ch3 (x y : SlabWave) :
    ‖fourier 1 x.1-fourier 1 y.1‖ ≤ Real.sqrt (FejerHolder.ch3 x y) ∧
    ‖fourier 1 x.2.1-fourier 1 y.2.1‖ ≤ Real.sqrt (FejerHolder.ch3 x y) ∧
    ‖fourier 1 x.2.2-fourier 1 y.2.2‖ ≤ Real.sqrt (FejerHolder.ch3 x y) := by
  unfold FejerHolder.ch3 chordSq
  have a := sq_nonneg ‖fourier 1 x.1-fourier 1 y.1‖
  have b := sq_nonneg ‖fourier 1 x.2.1-fourier 1 y.2.1‖
  have c := sq_nonneg ‖fourier 1 x.2.2-fourier 1 y.2.2‖
  refine ⟨?_,?_,?_⟩ <;> refine Real.le_sqrt_of_sq_le ?_ <;> linarith

theorem sqrt_sqrt_eq {a : ℝ} (h : 0 ≤ a) : Real.sqrt (Real.sqrt a)=a^(1/4:ℝ) := by
  rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul h]; norm_num

/-- The Hölder constant of `F`. -/
def FxL (ν T : ℝ) : ℝ := gxL ν T*(Real.sqrt 2*Real.sqrt (Wν ν+2))

/-- **`F` is `½`-Hölder in the chord metric of the torus.** -/
theorem Fx_holder (p : 0<ν) {T : ℝ} (hT : 0 ≤ T) (x y : SlabWave) :
    ‖Fx ν T x-Fx ν T y‖ ≤ FxL ν T*(FejerHolder.ch3 x y)^(1/4:ℝ) := by
  have W1 := one_le_W (ν:=ν)
  have L0 := gxL_nonneg p hT (ν:=ν)
  have ch0 : 0 ≤ FejerHolder.ch3 x y := by unfold FejerHolder.ch3 chordSq; positivity
  obtain ⟨c1,c2,c3⟩ := chord_le_ch3 x y
  set S := Real.sqrt (FejerHolder.ch3 x y)
  have hq : (FejerHolder.ch3 x y)^(1/4:ℝ)=Real.sqrt S := (sqrt_sqrt_eq ch0).symm
  rw [hq]
  have S0 : 0 ≤ S := Real.sqrt_nonneg _
  have s2 : 1 ≤ Real.sqrt 2 := by rw [show (1:ℝ)=Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  set α := repr x.1; set β := repr y.1
  have mα := repr_mem x.1; have mβ := repr_mem y.1
  have hx : x.1=(α : WaveCircle) := (coe_repr x.1).symm
  have hy : y.1=(β : WaveCircle) := (coe_repr y.1).symm
  have hWπ : 0<2*Wν ν/π := by positivity
  unfold Fx
  -- the arc bound in each of the two cases
  have arc : ∀ {a b : ℝ},abs (a-b) ≤ π → (fourier 1 (a : WaveCircle)-fourier 1 (b : WaveCircle))=
      fourier 1 x.1-fourier 1 y.1 → 2*Wν ν/π*abs (a-b) ≤ Wν ν*S := by
    intro a b h e
    have := chord_ge h
    rw [e] at this
    have : 2*Wν ν/π*abs (a-b)=Wν ν*(2/π*abs (a-b)) := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left ((by assumption : 2/π*abs (a-b) ≤ _).trans c1) (by linarith)
  have fin : ∀ {D : ℝ},0 ≤ D → D ≤ (Wν ν+2)*S → gxL ν T*(Real.sqrt 2*Real.sqrt D) ≤ FxL ν T*Real.sqrt S := by
    intro D D0 hD
    unfold FxL
    rw [mul_assoc,mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) L0
    rw [← Real.sqrt_mul (by linarith)]; exact Real.sqrt_le_sqrt hD
  rcases le_total (abs (α-β)) π with h|h
  · -- no seam crossing
    refine (gx_holder p hT _ _ _ _ _ _).trans ?_
    have a := arc h (by rw [← hx,← hy])
    have hd : dev (2*Wν ν/π*α) (2*Wν ν/π*β) x.2.1 x.2.2 y.2.1 y.2.2 ≤ (Wν ν+2)*S := by
      unfold dev
      rw [← mul_sub,abs_mul,abs_of_pos hWπ]
      linarith
    have := fin (dev_nonneg _ _ _ _ _ _) hd
    have hm : gxL ν T*Real.sqrt (dev (2*Wν ν/π*α) (2*Wν ν/π*β) x.2.1 x.2.2 y.2.1 y.2.2) ≤
        gxL ν T*(Real.sqrt 2*Real.sqrt (dev (2*Wν ν/π*α) (2*Wν ν/π*β) x.2.1 x.2.2 y.2.1 y.2.2)) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Real.sqrt_nonneg _) s2) L0
    linarith
  · -- across the seam: both values are small, as `g` vanishes at `±2W`
    have key : ∀ {a b : ℝ} {u v : WaveCircle × WaveCircle},-π ≤ a → a < π → -π ≤ b → b < π → π ≤ a-b →
        ‖fourier 1 ((a-2*π:ℝ) : WaveCircle)-fourier 1 (b : WaveCircle)‖ ≤ S →
        ‖gx ν T (2*Wν ν/π*a) u.1 u.2-gx ν T (2*Wν ν/π*b) v.1 v.2‖ ≤ FxL ν T*Real.sqrt S := by
      intro a b u v a1 a2 b1 b2 hab hc
      have z1 := gx_seam p T (ξ:=2*Wν ν) (by rw [abs_of_pos (by linarith)]) u.1 u.2
      have z2 := gx_seam p T (ξ:=-(2*Wν ν)) (by rw [abs_neg,abs_of_pos (by linarith)]) v.1 v.2
      have h1 := gx_holder p hT (2*Wν ν/π*a) (2*Wν ν) u.1 u.2 u.1 u.2
      have h2 := gx_holder p hT (-(2*Wν ν)) (2*Wν ν/π*b) v.1 v.2 v.1 v.2
      rw [z1,sub_zero] at h1; rw [z2,zero_sub,norm_neg] at h2
      have dz : ∀ (ξ ξ' : ℝ) (w : WaveCircle × WaveCircle),dev ξ ξ' w.1 w.2 w.1 w.2=abs (ξ-ξ') :=
        fun ξ ξ' w => by unfold dev; simp
      rw [dz _ _ u] at h1; rw [dz _ _ v] at h2
      have pa : 2*Wν ν/π*a ≤ 2*Wν ν := by
        rw [div_mul_eq_mul_div,div_le_iff₀ Real.pi_pos]; nlinarith
      have pb : -(2*Wν ν) ≤ 2*Wν ν/π*b := by
        rw [div_mul_eq_mul_div,le_div_iff₀ Real.pi_pos]; nlinarith
      rw [abs_of_nonpos (by linarith)] at h1
      rw [abs_of_nonpos (by linarith)] at h2
      have hl : abs (a-2*π-b) ≤ π := by rw [abs_le]; constructor <;> linarith
      have cg := (chord_ge hl).trans hc
      rw [abs_of_nonpos (by linarith)] at cg
      set A := -(2*Wν ν/π*a-2*Wν ν); set B := -(-(2*Wν ν)-2*Wν ν/π*b)
      have A0 : 0 ≤ A := by unfold A; linarith
      have B0 : 0 ≤ B := by unfold B; linarith
      have AB : A+B=2*Wν ν/π*(-(a-2*π-b)) := by unfold A B; field_simp; ring
      have hAB : A+B ≤ (Wν ν+2)*S := by
        rw [AB]
        have : 2*Wν ν/π*(-(a-2*π-b))=Wν ν*(2/π*(-(a-2*π-b))) := by ring
        rw [this]; nlinarith
      have hs : Real.sqrt A+Real.sqrt B ≤ Real.sqrt 2*Real.sqrt (A+B) := by
        rw [← Real.sqrt_mul (by norm_num)]
        have q1 := Real.sq_sqrt A0; have q2 := Real.sq_sqrt B0
        rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt A+Real.sqrt B)]
        apply Real.sqrt_le_sqrt; nlinarith [sq_nonneg (Real.sqrt A-Real.sqrt B)]
      refine (norm_sub_le _ _).trans ?_
      calc _ ≤ gxL ν T*Real.sqrt A+gxL ν T*Real.sqrt B := add_le_add h1 h2
        _ = gxL ν T*(Real.sqrt A+Real.sqrt B) := by ring
        _ ≤ gxL ν T*(Real.sqrt 2*Real.sqrt (A+B)) := mul_le_mul_of_nonneg_left hs L0
        _ ≤ _ := fin (by linarith) hAB
    have period : ∀ c : ℝ,((c-2*π:ℝ) : WaveCircle)=(c : WaveCircle) := fun c => by
      rw [AddCircle.coe_sub,AddCircle.coe_period,sub_zero]
    rcases le_total β α with o|o
    · have hab : π ≤ α-β := by rw [abs_of_nonneg (by linarith)] at h; exact h
      exact key (u:=x.2) (v:=y.2) mα.1 mα.2 mβ.1 mβ.2 hab (by rw [period,← hx,← hy]; exact c1)
    · have hab : π ≤ β-α := by rw [abs_of_nonpos (by linarith)] at h; linarith
      rw [norm_sub_rev]
      exact key (u:=y.2) (v:=x.2) mβ.1 mβ.2 mα.1 mα.2 hab (by rw [period,← hx,← hy,norm_sub_rev]; exact c1)

theorem ch3_self (x : SlabWave) : FejerHolder.ch3 x x=0 := by
  unfold FejerHolder.ch3 chordSq; simp

theorem ch3_cont (x : SlabWave) : Continuous (FejerHolder.ch3 x) := by
  unfold FejerHolder.ch3 chordSq; fun_prop

/-- `F` is continuous (from its Hölder bound). -/
theorem Fx_cont (p : 0<ν) {T : ℝ} (hT : 0 ≤ T) : Continuous (Fx ν T) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have hc : Tendsto (fun y => FxL ν T*(FejerHolder.ch3 x y)^(1/4:ℝ)) (nhds x) (nhds 0) := by
    have h1 : Tendsto (FejerHolder.ch3 x) (nhds x) (nhds 0) := by
      have := (ch3_cont x).tendsto x; rwa [ch3_self] at this
    have h2 := (Real.continuousAt_rpow_const 0 (1/4:ℝ) (Or.inr (by norm_num))).tendsto.comp h1
    rw [Real.zero_rpow (by norm_num)] at h2
    simpa using h2.const_mul (FxL ν T)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun y => ?_) hc
  rw [norm_sub_rev]; exact Fx_holder p hT x y

/-- The torus point of a wave vector and a sign: `x_1=πsΩ/(2W)`. -/
def xPt (ν : ℝ) (s : Bool) (k : SlabWave) : SlabWave :=
  (((π/(2*Wν ν)*(waveSign s*om ν k) : ℝ) : WaveCircle),k.2.1,k.2.2)

/-- **`F` recovers the symbol**: `F(x(s,k))=d_s^T(k)`. -/
theorem Fx_rep (p : 0<ν) (T : ℝ) (s : Bool) (k : SlabWave) : Fx ν T (xPt ν s k)=dT ν T k s := by
  unfold Fx xPt
  have W1 := one_le_W (ν:=ν)
  have b := om_le_W p k; have a0 : 0<om ν k := p.trans_le (omega_ge p k)
  have hs : abs (waveSign s)=1 := by cases s <;> simp [waveSign]
  have hb : abs (π/(2*Wν ν)*(waveSign s*om ν k)) ≤ π/2 := by
    rw [abs_mul,abs_mul,hs,one_mul,abs_of_pos a0,abs_of_pos (by positivity)]
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Real.pi_pos]
  rw [abs_le] at hb
  simp only
  rw [repr_coe (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  have : 2*Wν ν/π*(π/(2*Wν ν)*(waveSign s*om ν k))=waveSign s*om ν k := by
    field_simp
  rw [this,gx_rep p]

theorem repr_neg (x : WaveCircle) (h : -π<repr x) : repr (-x)=-repr x := by
  have m := repr_mem x
  conv_lhs => rw [← coe_repr x]
  rw [← AddCircle.coe_neg,repr_coe (by linarith) (by linarith)]

/-- **Conjugation symmetry on the torus**: `F(-x_1,x_⊥)=\overline{F(x)}`. -/
theorem Fx_conj (p : 0<ν) (T : ℝ) (x : SlabWave) : Fx ν T (-x.1,x.2.1,x.2.2)=conj (Fx ν T x) := by
  unfold Fx
  simp only
  have m := repr_mem x.1
  have W1 := one_le_W (ν:=ν)
  rcases eq_or_lt_of_le m.1 with h|h
  · -- the seam point
    have hx : x.1=((-π:ℝ) : WaveCircle) := by rw [h]; exact (coe_repr x.1).symm
    have hn : -x.1=((-π:ℝ) : WaveCircle) := by
      rw [hx,← AddCircle.coe_neg,neg_neg]
      have e : ((π:ℝ) : WaveCircle)=((-π+2*π:ℝ) : WaveCircle) := by congr 1; ring
      rw [e,AddCircle.coe_add,AddCircle.coe_period,add_zero]
    rw [hn,repr_coe (le_refl _) (by linarith [Real.pi_pos]),← h]
    have e : 2*Wν ν/π*(-π)=-(2*Wν ν) := by field_simp
    rw [e,gx_seam p T (by rw [abs_neg,abs_of_pos (by linarith)]),map_zero]
  · rw [repr_neg x.1 h,mul_neg,gx_neg p]

theorem Fx_refl2 (p : 0<ν) (T : ℝ) (x : SlabWave) : Fx ν T (x.1,-x.2.1,x.2.2)=Fx ν T x := by
  unfold Fx; exact gx_refl2 p T _ _ _

theorem Fx_refl3 (p : 0<ν) (T : ℝ) (x : SlabWave) : Fx ν T (x.1,x.2.1,-x.2.2)=Fx ν T x := by
  unfold Fx; exact gx_refl3 p T _ _ _

theorem Fx_bound (p : 0<ν) {T : ℝ} (hT : 0 ≤ T) (x : SlabWave) : ‖Fx ν T x‖ ≤ dB ν T := by
  unfold Fx; exact gx_bound p hT _ _ _

end

end SlabHeat3D.EulerSum
