import SlabHeat3D.M4GrFourierPer

/-!
# M4: le:gr-fourier — real coefficients and reflection-invariant family

"The coefficients are bounded by the supremum of the function; reflection and
conjugation symmetry make them real". With `F(-x)=\\overline{F(x)}` (conjugation
in `x_1`, evenness in `x_2,x_3`) every Fourier coefficient of `F` is real, and
evenness in `x_2` (resp. `x_3`) makes the coefficient family invariant under
the reflection of `z_1` (resp. `z_2`).
-/

namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Real FejerHolder
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped ComplexConjugate
variable {ν : ℝ}

theorem fourier_neg_arg (m : ℤ) (x : WaveCircle) : fourier m (-x)=conj (fourier m x) := by
  rw [fourier_apply,smul_neg]; exact fourier_neg'

theorem fourier_neg_neg (m : ℤ) (x : WaveCircle) : fourier (-m) (-x)=fourier m x := by
  rw [fourier_apply,fourier_apply,neg_smul_neg]

theorem Fx_neg (p : 0<ν) (T : ℝ) (y : SlabWave) : Fx ν T (-y)=conj (Fx ν T y) := by
  have e : -y=(-y.1,-y.2.1,-y.2.2) := rfl
  rw [e,Fx_refl3 p T (-y.1,-y.2.1,y.2.2),Fx_refl2 p T (-y.1,y.2.1,y.2.2)]
  exact Fx_conj p T y

theorem integral_invol {f : SlabWave → ℂ} {R : SlabWave → SlabWave} (hR2 : ∀ y,R (R y)=y)
    (hm : Measurable R) (hP : MeasurePreserving R waveLaw waveLaw) :
    ∫ y,f (R y) ∂waveLaw=∫ y,f y ∂waveLaw := by
  let E := MeasurableEquiv.ofInvolutive R hR2 hm
  have hE : MeasurePreserving E waveLaw waveLaw := hP
  exact hE.integral_comp' f

theorem neg_mp : MeasurePreserving (fun y : SlabWave => -y) waveLaw waveLaw := by
  unfold waveLaw
  exact haar_neg_preserving.prod (haar_neg_preserving.prod haar_neg_preserving)

/-- **The Fejér coefficients of `F` are real.** -/
theorem coef_real (p : 0<ν) {T : ℝ} (hT : 0 ≤ T) (N : ℕ) (r : FejerIdx3 N) :
    conj (coef3 N (Fx ν T) r)=coef3 N (Fx ν T) r := by
  unfold coef3
  rw [map_div₀]
  have hd : conj (((N:ℂ)+1)^3)=((N:ℂ)+1)^3 := by simp [map_pow]
  rw [hd]
  congr 1
  rw [← integral_conj]
  rw [← integral_invol (R:=fun y : SlabWave => -y) (fun y => neg_neg y) measurable_neg neg_mp]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [map_mul,Complex.conj_conj]
  have e1 := Fx_neg p T y
  rw [Prod.fst_neg,Prod.snd_neg,Prod.fst_neg,Prod.snd_neg,Fx_neg p T,fourier_neg_arg,fourier_neg_arg,
    fourier_neg_arg]
  simp only [map_mul,Complex.conj_conj]

/-- Swapping a Fejér pair negates its frequency. -/
def pswap {N : ℕ} (q : FejerPair N) : FejerPair N := (q.2,q.1)

theorem freq_pswap {N : ℕ} (q : FejerPair N) : fejerFreq (pswap q)=-fejerFreq q := by
  unfold fejerFreq pswap; ring

theorem refl2_mp : MeasurePreserving (fun y : SlabWave => (y.1,-y.2.1,y.2.2)) waveLaw waveLaw := by
  unfold waveLaw
  exact (MeasurePreserving.id waveHaar).prod (haar_neg_preserving.prod (MeasurePreserving.id waveHaar))

theorem refl3_mp : MeasurePreserving (fun y : SlabWave => (y.1,y.2.1,-y.2.2)) waveLaw waveLaw := by
  unfold waveLaw
  exact (MeasurePreserving.id waveHaar).prod ((MeasurePreserving.id waveHaar).prod haar_neg_preserving)

/-- **Reflection invariance in `z_1`.** -/
theorem coef_swap2 (p : 0<ν) (T : ℝ) (N : ℕ) (r : FejerIdx3 N) :
    coef3 N (Fx ν T) (r.1,pswap r.2.1,r.2.2)=coef3 N (Fx ν T) r := by
  unfold coef3
  congr 1
  rw [← integral_invol (R:=fun y : SlabWave => (y.1,-y.2.1,y.2.2)) (fun y => by simp) (by fun_prop) refl2_mp]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  rw [Fx_refl2 p T,freq_pswap,fourier_neg_neg]

/-- **Reflection invariance in `z_2`.** -/
theorem coef_swap3 (p : 0<ν) (T : ℝ) (N : ℕ) (r : FejerIdx3 N) :
    coef3 N (Fx ν T) (r.1,r.2.1,pswap r.2.2)=coef3 N (Fx ν T) r := by
  unfold coef3
  congr 1
  rw [← integral_invol (R:=fun y : SlabWave => (y.1,y.2.1,-y.2.2)) (fun y => by simp) (by fun_prop) refl3_mp]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  rw [Fx_refl3 p T,freq_pswap,fourier_neg_neg]

/-! ### Polynomial dependence of the constants on `T` -/

theorem legLip_poly (p : 0<ν) {T : ℝ} (hT : 1 ≤ T) : legLip ν T ≤ legLip ν 1*T := by
  unfold legLip
  rw [abs_of_nonneg (by linarith),abs_one]
  have a : 0 ≤ T/(2*ν^3) := by positivity
  have b : 0<1/ν^4 := by positivity
  have : 1/ν^4 ≤ 1/ν^4*T := le_mul_of_one_le_right b.le hT
  have e : T/(2*ν^3)=1/(2*ν^3)*T := by ring
  nlinarith

theorem dLip_poly (p : 0<ν) {T : ℝ} (hT : 1 ≤ T) : dLip ν T ≤ dLip ν 1*T^2 := by
  unfold dLip
  have l := legLip_poly p hT
  have l0 : 0 ≤ legLip ν 1 := by unfold legLip; positivity
  set c0 := (1/ν^2)^2*legLip ν 0/ν+(1/ν^2)^3/ν^3
  have c00 : 0 ≤ c0 := by unfold c0 legLip; positivity
  set K := (1/ν^2)^2
  have K0 : 0 ≤ K := by positivity
  set J := (1/ν^2)^3
  have J0 : 0 ≤ J := by positivity
  have T2 : 1 ≤ T^2 := by nlinarith
  have h1 : 3*c0 ≤ 3*c0*T^2 := le_mul_of_one_le_right (by positivity) T2
  have h2 : 3*T*(K*legLip ν T) ≤ 3*(K*legLip ν 1)*T^2 := by
    have : K*legLip ν T ≤ K*(legLip ν 1*T) := mul_le_mul_of_nonneg_left l K0
    nlinarith
  have h3 : 3*T*(J*T/ν)=3*(J/ν)*T^2 := by ring
  have e : 3*c0+3*1*(K*legLip ν 1+J*1/ν)=3*c0+3*(K*legLip ν 1)+3*(J/ν) := by ring
  rw [e]
  nlinarith

theorem dB_poly (p : 0<ν) {T : ℝ} (hT : 1 ≤ T) : dB ν T ≤ dB ν 1*T := by
  unfold dB
  have a : 0 ≤ 3*(1/ν^2)^3/ν := by positivity
  have b : 0 ≤ (1/ν^2)^3 := by positivity
  nlinarith

theorem gLip_poly (p : 0<ν) {T : ℝ} (hT : 1 ≤ T) : gLip ν T ≤ gLip ν 1*T^2 := by
  unfold gLip
  have W1 := one_le_W (ν:=ν)
  have K0 : 0 ≤ (Wν ν+1)*Real.sqrt (2*Wν ν+4)+Real.sqrt (2*Wν ν) :=
    add_nonneg (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have := mul_le_mul_of_nonneg_right (dLip_poly p hT) K0
  linarith

theorem gxL_poly (p : 0<ν) {T : ℝ} (hT : 1 ≤ T) : gxL ν T ≤ gxL ν 1*T^2 := by
  unfold gxL
  have T2 : T ≤ T^2 := by nlinarith
  have g := gLip_poly p hT
  have d := dB_poly p hT
  have d1 : 0 ≤ dB ν 1 := dB_nonneg p (by norm_num)
  have sc := Real.sqrt_nonneg (cutLip ν)
  have h1 : dB ν T*Real.sqrt (cutLip ν) ≤ dB ν 1*Real.sqrt (cutLip ν)*T^2 := by
    have := mul_le_mul_of_nonneg_right d sc
    have : dB ν 1*T*Real.sqrt (cutLip ν) ≤ dB ν 1*T^2*Real.sqrt (cutLip ν) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left T2 d1) sc
    nlinarith
  have s2 := Real.sqrt_nonneg 2
  have := mul_le_mul_of_nonneg_left (add_le_add h1 g) s2
  nlinarith

theorem FxL_poly (p : 0<ν) {T : ℝ} (hT : 1 ≤ T) : FxL ν T ≤ FxL ν 1*T^2 := by
  unfold FxL
  have := mul_le_mul_of_nonneg_right (gxL_poly p hT) (by positivity : 0 ≤ Real.sqrt 2*Real.sqrt (Wν ν+2))
  linarith

theorem FxL_pos (p : 0<ν) {T : ℝ} (hT : 0 ≤ T) : 0<FxL ν T := by
  have W1 := one_le_W (ν:=ν)
  have dB0 : 0<dB ν T := by unfold dB; positivity
  have c0 : 0<cutLip ν := by
    unfold cutLip
    have : 0<1/Wν ν := by apply div_pos one_pos; linarith
    have : 0<2/ν := by positivity
    linarith
  unfold FxL gxL
  have := gLip_nonneg p hT (ν:=ν)
  have : 0<dB ν T*Real.sqrt (cutLip ν)+gLip ν T := by
    have := mul_pos dB0 (Real.sqrt_pos.2 c0); linarith
  have : 0<Real.sqrt (Wν ν+2) := Real.sqrt_pos.2 (by linarith)
  positivity

/-! ### The approximation -/

/-- The time `τ_r=2πm_1/(4W)` of an index. -/
def tauR {N : ℕ} (ν : ℝ) (r : FejerIdx3 N) : ℝ := (fejerFreq r.1:ℝ)*π/(2*Wν ν)

/-- The transverse shift `z_r=(m_2,m_3)` of an index. -/
def zR {N : ℕ} (r : FejerIdx3 N) : ℤ × ℤ := (fejerFreq r.2.1,fejerFreq r.2.2)

/-- The real coefficient `a_r`. -/
def aR (ν T : ℝ) (N : ℕ) (r : FejerIdx3 N) : ℝ := (coef3 N (Fx ν T) r).re

theorem approx_N (p : 0<ν) {T : ℝ} (hT : 0 ≤ T) (N : ℕ) (s : Bool) (k : SlabWave) :
    ‖dT ν T k s-∑ r : FejerIdx3 N,(aR ν T N r:ℂ)*Complex.exp (Complex.I*(tauR ν r*(waveSign s*om ν k)))*
      (fourier (zR r).1 k.2.1*fourier (zR r).2 k.2.2)‖ ≤ FxL ν T*(12/((N:ℝ)+1))^(1/4:ℝ) := by
  have W1 := one_le_W (ν:=ν)
  have hF := Fx_cont p hT (ν:=ν)
  have H := fejer_holder N hF (FxL_pos p hT).le (Fx_holder p hT) (xPt ν s k)
  rw [fejer_poly N hF] at H
  rw [← Fx_rep p T s k,norm_sub_rev]
  convert H using 3
  refine Finset.sum_congr rfl fun r _ => ?_
  have hre : (aR ν T N r:ℂ)=coef3 N (Fx ν T) r := by
    unfold aR; exact Complex.conj_eq_iff_re.1 (coef_real p hT N r)
  rw [hre,mul_assoc]
  congr 2
  unfold xPt tauR
  simp only
  rw [fourier_coe_apply]
  congr 1
  push_cast
  field_simp

theorem card_idx (N : ℕ) : (Fintype.card (FejerIdx3 N):ℝ)=((N:ℝ)+1)^6 := by
  simp only [Fintype.card_prod,Fintype.card_fin]; push_cast; ring

theorem sum_aR (p : 0<ν) {T : ℝ} (hT : 0 ≤ T) (N : ℕ) :
    ∑ r : FejerIdx3 N,abs (aR ν T N r) ≤ dB ν T*((N:ℝ)+1)^3 := by
  have h : ∀ r : FejerIdx3 N,abs (aR ν T N r) ≤ dB ν T/((N:ℝ)+1)^3 := fun r =>
    (Complex.abs_re_le_norm _).trans (coef3_bound N (Fx_bound p hT) r)
  refine (Finset.sum_le_sum fun r _ => h r).trans (le_of_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,card_idx]
  have : (0:ℝ)<(N:ℝ)+1 := by positivity
  field_simp

theorem tau_le {N : ℕ} (r : FejerIdx3 N) : abs (tauR ν r) ≤ 2*N := by
  have W1 := one_le_W (ν:=ν)
  have f := fejer_freq_le r.1
  have f' : abs (fejerFreq r.1:ℝ) ≤ N := by exact_mod_cast f
  unfold tauR
  rw [abs_div,abs_mul,abs_of_pos Real.pi_pos,abs_of_pos (by linarith : (0:ℝ)<2*Wν ν),div_le_iff₀ (by linarith)]
  have := Real.pi_le_four
  have N0 : (0:ℝ) ≤ N := by positivity
  have a0 := abs_nonneg (fejerFreq r.1:ℝ)
  have : abs (fejerFreq r.1:ℝ)*π ≤ N*4 := mul_le_mul f' this Real.pi_pos.le N0
  nlinarith

/-- The pair swap as an equivalence. -/
def pswapE (N : ℕ) : FejerPair N ≃ FejerPair N := Equiv.prodComm _ _

/-- **Lemma le:gr-fourier.** Real coefficients `a`, real times `τ` and transverse shifts `z`
with `sup_{s,k}|d_s^T(k)-∑a e^{iτsΩ(k)}e^{iz·k_⊥}|≤T^{-2}` and
`#+∑|a|+max(|τ|+|z|)≤T^{C_0}`; the family is invariant under the reflections of `z`. -/
theorem gr_fourier (p : 0<ν) : ∃ C0 : ℝ,∀ T : ℝ,2 ≤ T → ∃ (ι : Type) (_ : Fintype ι) (a τ : ι → ℝ) (z : ι → ℤ × ℤ),
    (∀ (s : Bool) (k : SlabWave),‖dT ν T k s-∑ i,(a i:ℂ)*Complex.exp (Complex.I*(τ i*(waveSign s*om ν k)))*
      (fourier (z i).1 k.2.1*fourier (z i).2 k.2.2)‖ ≤ T^(-2:ℝ)) ∧
    (∀ i,(Fintype.card ι:ℝ)+∑ j,abs (a j)+(abs (τ i)+abs ((z i).1:ℝ)+abs ((z i).2:ℝ)) ≤ T^C0) ∧
    (∃ ρ : ι ≃ ι,∀ i,a (ρ i)=a i ∧ τ (ρ i)=τ i ∧ z (ρ i)=(-(z i).1,(z i).2)) ∧
    (∃ ρ : ι ≃ ι,∀ i,a (ρ i)=a i ∧ τ (ρ i)=τ i ∧ z (ρ i)=((z i).1,-(z i).2)) := by
  set A := FxL ν 1
  set B := dB ν 1
  have A0 : 0<A := FxL_pos p (by norm_num)
  have B0 : 0 ≤ B := dB_nonneg p (by norm_num)
  set D := 12*A^4+1
  have D1 : 1 ≤ D := by unfold D; have := pow_pos A0 4; linarith
  set E := (D+1)^6+B*(D+1)^3+4*D
  have E0 : 0 ≤ E := by unfold E; positivity
  refine ⟨97+Real.logb 2 (E+1),fun T hT => ?_⟩
  have T1 : 1 ≤ T := by linarith
  have T0 : 0 ≤ T := by linarith
  set L := FxL ν T
  have L0 : 0<L := FxL_pos p T0
  have LA : L ≤ A*T^2 := FxL_poly p T1
  set N := ⌈12*L^4*T^8⌉₊
  have hN : 12*L^4*T^8 ≤ (N:ℝ) := Nat.le_ceil _
  have hN' : (N:ℝ) < 12*L^4*T^8+1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨FejerIdx3 N,inferInstance,aR ν T N,tauR ν,zR,?_,?_,?_,?_⟩
  · -- the error
    intro s k
    refine (approx_N p T0 N s k).trans ?_
    have Np : (0:ℝ)<(N:ℝ)+1 := by positivity
    have q : 12/((N:ℝ)+1) ≤ (1/(L*T^2))^4 := by
      rw [div_le_iff₀ Np,div_pow,one_pow,mul_pow,← pow_mul]
      rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)]
      have : T^(2*4)=T^8 := by norm_num
      rw [this]
      nlinarith
    have q2 : (12/((N:ℝ)+1))^(1/4:ℝ) ≤ 1/(L*T^2) := by
      calc (12/((N:ℝ)+1))^(1/4:ℝ) ≤ ((1/(L*T^2))^4)^(1/4:ℝ) :=
            Real.rpow_le_rpow (by positivity) q (by norm_num)
        _ = 1/(L*T^2) := by
            rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity)]; norm_num
    calc L*(12/((N:ℝ)+1))^(1/4:ℝ) ≤ L*(1/(L*T^2)) := mul_le_mul_of_nonneg_left q2 L0.le
      _ = T^(-2:ℝ) := by
          rw [Real.rpow_neg T0,Real.rpow_two]; field_simp
  · -- the size
    intro i
    have T16 : 1 ≤ T^16 := one_le_pow₀ T1
    have hL4 : L^4 ≤ A^4*T^8 := by
      calc L^4 ≤ (A*T^2)^4 := pow_le_pow_left₀ L0.le LA 4
        _ = A^4*T^8 := by ring
    have hL12 : 12*L^4*T^8 ≤ 12*A^4*T^16 := by
      have := mul_le_mul_of_nonneg_right hL4 (by positivity : (0:ℝ) ≤ 12*T^8)
      have e : 12*A^4*T^16=A^4*T^8*(12*T^8) := by ring
      linarith
    have hN0 : (N:ℝ) ≤ D*T^16 := by
      have e : D*T^16=12*A^4*T^16+T^16 := by unfold D; ring
      linarith
    have hND : (N:ℝ)+1 ≤ (D+1)*T^16 := by
      have e : (D+1)*T^16=D*T^16+T^16 := by ring
      linarith
    have c := card_idx N
    have sa := sum_aR p T0 N
    have dBT := dB_poly p T1
    have t := tau_le (ν:=ν) i
    have z1 : abs ((zR i).1:ℝ) ≤ N := by exact_mod_cast fejer_freq_le i.2.1
    have z2 : abs ((zR i).2:ℝ) ≤ N := by exact_mod_cast fejer_freq_le i.2.2
    have N1 : (0:ℝ) ≤ (N:ℝ)+1 := by positivity
    have P6 : ((N:ℝ)+1)^6 ≤ (D+1)^6*T^96 := by
      calc ((N:ℝ)+1)^6 ≤ ((D+1)*T^16)^6 := pow_le_pow_left₀ N1 hND 6
        _ = _ := by ring
    have P3 : ((N:ℝ)+1)^3 ≤ (D+1)^3*T^48 := by
      calc ((N:ℝ)+1)^3 ≤ ((D+1)*T^16)^3 := pow_le_pow_left₀ N1 hND 3
        _ = _ := by ring
    have tot : (Fintype.card (FejerIdx3 N):ℝ)+∑ j,abs (aR ν T N j)+
        (abs (tauR ν i)+abs ((zR i).1:ℝ)+abs ((zR i).2:ℝ)) ≤ E*T^97 := by
      rw [c]
      have h97a : T^96 ≤ T^97 := pow_le_pow_right₀ T1 (by norm_num)
      have h97b : T*T^48 ≤ T^97 := by rw [← pow_succ']; exact pow_le_pow_right₀ T1 (by norm_num)
      have h97c : T^16 ≤ T^97 := pow_le_pow_right₀ T1 (by norm_num)
      have s1 : ∑ j,abs (aR ν T N j) ≤ B*(D+1)^3*(T*T^48) := by
        calc _ ≤ dB ν T*((N:ℝ)+1)^3 := sa
          _ ≤ (B*T)*((D+1)^3*T^48) := mul_le_mul dBT P3 (by positivity) (by positivity)
          _ = _ := by ring
      have s2 : abs (tauR ν i)+abs ((zR i).1:ℝ)+abs ((zR i).2:ℝ) ≤ 4*D*T^16 := by nlinarith
      have D6 : 0 ≤ (D+1)^6 := by positivity
      have D3 : 0 ≤ B*(D+1)^3 := by positivity
      unfold E
      nlinarith [mul_le_mul_of_nonneg_left h97a D6,mul_le_mul_of_nonneg_left h97b D3,
        mul_le_mul_of_nonneg_left h97c (by linarith : (0:ℝ) ≤ 4*D)]
    refine tot.trans ?_
    rw [Real.rpow_add (by linarith)]
    have e97 : T^(97:ℝ)=T^(97:ℕ) := by exact_mod_cast Real.rpow_natCast T 97
    rw [e97]
    have h2 : E+1 ≤ T^(Real.logb 2 (E+1)) := by
      have l0 : 0 ≤ Real.logb 2 (E+1) := Real.logb_nonneg (by norm_num) (by linarith)
      calc E+1=(2:ℝ)^(Real.logb 2 (E+1)) := (Real.rpow_logb (by norm_num) (by norm_num) (by linarith)).symm
        _ ≤ _ := Real.rpow_le_rpow (by norm_num) hT l0
    have : (0:ℝ) ≤ T^97 := by positivity
    nlinarith
  · refine ⟨Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (pswapE N) (Equiv.refl _)),fun i => ?_⟩
    refine ⟨?_,rfl,?_⟩
    · unfold aR
      have := coef_swap2 p T N i
      simp only [Equiv.prodCongr_apply,Equiv.coe_refl,Prod.map,id]
      exact congrArg Complex.re this
    · simp only [zR,Equiv.prodCongr_apply,Equiv.coe_refl,Prod.map,id]
      show (fejerFreq (pswap i.2.1),fejerFreq i.2.2)=_
      rw [freq_pswap]
  · refine ⟨Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) (pswapE N)),fun i => ?_⟩
    refine ⟨?_,rfl,?_⟩
    · unfold aR
      have := coef_swap3 p T N i
      simp only [Equiv.prodCongr_apply,Equiv.coe_refl,Prod.map,id]
      exact congrArg Complex.re this
    · simp only [zR,Equiv.prodCongr_apply,Equiv.coe_refl,Prod.map,id]
      show (fejerFreq i.2.1,fejerFreq (pswap i.2.2))=_
      rw [freq_pswap]

end

end SlabHeat3D.EulerSum
