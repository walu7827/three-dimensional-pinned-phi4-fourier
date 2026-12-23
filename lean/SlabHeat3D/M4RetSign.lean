import SlabHeat3D.M4RetTime

/-!
# M4: the weighted return with signed amplitudes, one resonant pattern at a time

directional.tex, end of the proof of le:dir-return: "the diagonal real part is now the half-line
integral of a convolution of three weighted amplitudes `∑_σa_σe^{iσtΩ}/(2Ω²)`; the dispersive
bound gives an integrable tail, and removing the width as in le:lambda gives eq:dir-J", where the
sum over `σ` is kept (`a_σ` need not be even). Here the outer mode is `e^{itΩ(k_0)}` (outer sign
`s=+`), two legs carry the signed amplitudes `g_ie^{iσ_itΩ}/Ω²` with fixed signs `σ_1,σ_2`, and the
third is the bare link `cos(tΩ)/Ω²` (both signs, weight one; the dispersive bound is used on it
only). Taking the real part, the time integral is `½∑_{σ_3}` of cosines of the four-wave phases; the
fixed pair `(σ_1,σ_2)` meets exactly one resonant pattern, `(+,+)` none. The result is a continuous
representative for one resonant pattern of eq:dir-J.
-/

namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped Real NNReal ENNReal ComplexConjugate
local notation "Fn" => PacketPoint → ℂ
variable {ν : ℝ} (p : 0<ν)
local notation "ω" => fun k : SlabWave => bareFrequency ν (0,k)
local notation "μ₀" => volume.restrict (Ioi (0:ℝ))
local notation "ρ" => (regularResonance ν p : Measure FreeWaves)

open private shifted_power from SlabHeat3D.RemoveTimeDamping

/-- The signed amplitude `e^{iσtΩ(k)}/Ω(k)²`, `σ=waveSign b`. -/
def sAmp (ν : ℝ) (b : Bool) (x : ℝ × SlabWave) : ℂ :=
  Complex.exp ((waveSign b*x.1*bareFrequency ν (0,x.2):ℝ)*Complex.I)/(bareFrequency ν (0,x.2):ℂ)^2

/-- The signed weighted link `g(k)e^{iσtΩ(k)}/Ω(k)²`. -/
def slink (ν : ℝ) (b : Bool) (g : SlabWave → ℂ) (t : ℝ) : Fn := fun x => g x.2*sAmp ν b (t,x.2)

/-- The signed weighted `h_t`. -/
def hS (ν : ℝ) (b1 b2 : Bool) (g1 g2 : SlabWave → ℂ) (t : ℝ) (k : SlabWave) :=
  triSum (slink ν b1 g1 t) (slink ν b2 g2 t) (link205 ν t) k

include p in
theorem sq_le_omega (k : SlabWave) : ν^2 ≤ bareFrequency ν (0,k)^2 := by
  have a (x : WaveCircle) : (fourier 1 x).re≤1 :=
    (Complex.re_le_norm _).trans_eq (Circle.norm_coe _)
  rw [bare_frequency_square p]
  simp only [limitingNormalMass]
  linarith only [a k.1,a k.2.1,a k.2.2]

include p in
theorem sAmp_cont (b : Bool) : Continuous (sAmp ν b) := by
  have w : Continuous fun k : SlabWave => bareFrequency ν (0,k) :=
    (dispersion_cont ν).comp (continuous_const.prodMk continuous_id)
  refine (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
    ((continuous_const.mul continuous_fst).mul (w.comp continuous_snd))).mul continuous_const)).div
    ((Complex.continuous_ofReal.comp (w.comp continuous_snd)).pow 2) fun x => ?_
  exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (bare_frequency_pos p _).ne')

include p in
theorem sAmp_bound (b : Bool) (x : ℝ × SlabWave) : ‖sAmp ν b x‖ ≤ 1/ν^2 := by
  rw [sAmp,norm_div,Complex.norm_exp_ofReal_mul_I,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (bare_frequency_pos p _)]
  exact div_le_div_of_nonneg_left zero_le_one (by positivity) (sq_le_omega p x.2)

theorem near_cont {E : ℝ × SlabWave → ℂ} (c : Continuous E) (t : ℝ) {δ : ℝ} (d : 0<δ) :
    ∀ᶠ s in 𝓝 t,∀ k,‖E (s,k)-E (t,k)‖≤δ := by
  let L : C(ℝ × SlabWave,ℂ) := ⟨_,c⟩
  filter_upwards [L.curry.continuous.continuousAt (x:=t) (Metric.ball_mem_nhds _ d)] with s hs k
  rw [←dist_eq_norm]
  exact (ContinuousMap.dist_apply_le_dist (f:=L.curry s) (g:=L.curry t) k).trans
    (show dist (L.curry s) (L.curry t)<δ from hs).le

variable {g1 g2 : SlabWave → ℂ} {G1 G2 : ℝ} {b1 b2 : Bool}

include p in
theorem slink_cont {g : SlabWave → ℂ} (cg : Continuous g) (b : Bool) :
    Continuous fun x : ℝ × SlabWave => slink ν b g x.1 (0,x.2) :=
  (cg.comp continuous_snd).mul ((sAmp_cont p b).comp (continuous_fst.prodMk continuous_snd))

include p in
theorem slink_bound {g : SlabWave → ℂ} {G : ℝ} (bg : ∀ k,‖g k‖ ≤ G) (b : Bool) (t : ℝ) (k : SlabWave) :
    ‖slink ν b g t (0,k)‖ ≤ G*(1/ν^2) := by
  rw [slink,norm_mul]
  exact mul_le_mul (bg k) (sAmp_bound p b _) (norm_nonneg _) ((norm_nonneg _).trans (bg k))

include p in
theorem hS_decay (c1 : Continuous g1) (c2 : Continuous g2) (p1 : 0 ≤ G1) (p2 : 0 ≤ G2)
    (bd1 : ∀ k,‖g1 k‖ ≤ G1) (bd2 : ∀ k,‖g2 k‖ ≤ G2) :
    ∃ C : ℝ,0<C ∧ ∀ t : ℝ,0 ≤ t → ∀ k,‖hS ν b1 b2 g1 g2 t k‖ ≤ C*(1+t)^(-(7:ℝ)/6) := by
  obtain ⟨D,d,a⟩ := bare_position_decay p
  set Q := ((G1*(1/ν^2))^2+(G2*(1/ν^2))^2)/2
  refine ⟨D*Q+1,by positivity,fun t ht k => ?_⟩
  have hw := dispersion_weight_pos ht
  have hM : ∀ h,‖localCoefficient (link205 ν t) 0 h‖ ≤ D/dispersionWeight t := fun h => by
    rw [le_div_iff₀ hw,mul_comm]; exact a t ht 0 h
  have := tri_bound (slink_cont p c1 b1).curry_right (slink_cont p c2 b2).curry_right (by positivity)
    (by positivity) (slink_bound p bd1 b1 t) (slink_bound p bd2 b2 t) (by positivity) hM k
  have e : D/dispersionWeight t=D*(1+t)^(-(7:ℝ)/6) := by
    rw [dispersionWeight,neg_div,Real.rpow_neg (by linarith),div_eq_mul_inv]
  rw [hS]
  calc _ ≤ D/dispersionWeight t*Q := this
    _=(D*Q)*(1+t)^(-(7:ℝ)/6) := by rw [e]; ring
    _ ≤ _ := by have := Real.rpow_nonneg (show (0:ℝ) ≤ 1+t by linarith) (-(7:ℝ)/6); nlinarith

include p in
theorem hS_slice (c1 : Continuous g1) (c2 : Continuous g2) (p1 : 0 ≤ G1) (p2 : 0 ≤ G2)
    (bd1 : ∀ k,‖g1 k‖ ≤ G1) (bd2 : ∀ k,‖g2 k‖ ≤ G2) (t : ℝ) : Continuous (hS ν b1 b2 g1 g2 t) := by
  have cl : Continuous fun k : SlabWave => link205 ν t (0,k) := (link_cont205 p).curry_right
  have s := (tri_summable (slink_cont p c1 b1).curry_right (slink_cont p c2 b2).curry_right (by positivity)
    (by positivity) (slink_bound p bd1 b1 t) (slink_bound p bd2 b2 t) (by positivity : (0:ℝ) ≤ 1/ν^2)
    (coeff_bound205 cl (by positivity) (link_bound205 p t)) 0).norm
  unfold hS triSum
  apply continuous_tsum _ s
  · intro h k
    simp only [norm_mul (stepWave _ _),wave_unit205,one_mul,le_refl]
  · intro h
    unfold stepWave
    fun_prop

include p in
/-- **Joint continuity of the signed `h_t`.** -/
theorem hS_cont (c1 : Continuous g1) (c2 : Continuous g2) (p1 : 0 ≤ G1) (p2 : 0 ≤ G2)
    (bd1 : ∀ k,‖g1 k‖ ≤ G1) (bd2 : ∀ k,‖g2 k‖ ≤ G2) :
    Continuous fun x : ℝ × SlabWave => hS ν b1 b2 g1 g2 x.1 x.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t,k⟩
  apply Metric.tendsto_nhds.mpr
  intro ε he
  set G := G1+G2+1
  set K := G*(1/ν^2)
  have hK : 0<K := by positivity
  set δ := ε/2/(3*K^2)/G
  have d : 0<δ := by positivity
  have u : Tendsto Prod.fst (𝓝 (t,k)) (𝓝 t) := continuous_fst.continuousAt
  have v : Tendsto (fun x : ℝ × SlabWave => hS ν b1 b2 g1 g2 t x.2) (𝓝 (t,k))
      (𝓝 (hS ν b1 b2 g1 g2 t k)) :=
    ((hS_slice p c1 c2 p1 p2 bd1 bd2 t).comp continuous_snd).continuousAt
  filter_upwards [u.eventually (link_near205 p t d),u.eventually (near_cont (sAmp_cont p b1) t d),
    u.eventually (near_cont (sAmp_cont p b2) t d),
    Metric.tendsto_nhds.mp v (ε/2) (by positivity)] with x hx hx1 hx2 hy
  refine (dist_triangle _ (hS ν b1 b2 g1 g2 t x.2) _).trans_lt ?_
  have hb : ∀ {g : SlabWave → ℂ} {Gg : ℝ},(∀ k,‖g k‖ ≤ Gg) → Gg ≤ G → ∀ b s k,‖slink ν b g s (0,k)‖ ≤ K :=
    fun bg hG b s k => (slink_bound p bg b s k).trans
      (mul_le_mul_of_nonneg_right hG (by positivity))
  have hl : ∀ s k,‖link205 ν s (0,k)‖ ≤ K := fun s k =>
    (link_bound205 p s k).trans (by rw [show K=G*(1/ν^2) from rfl]; nlinarith [show (0:ℝ) < 1/ν^2 by positivity])
  have he : ∀ {g : SlabWave → ℂ} {Gg : ℝ} {b : Bool},(∀ k,‖g k‖ ≤ Gg) → Gg ≤ G →
      (∀ k,‖sAmp ν b (x.1,k)-sAmp ν b (t,k)‖ ≤ δ) → ∀ k,
      ‖slink ν b g x.1 (0,k)-slink ν b g t (0,k)‖ ≤ G*δ := fun bg hG hn k => by
    rw [slink,slink,← mul_sub,norm_mul]
    exact mul_le_mul ((bg k).trans hG) (hn k) (norm_nonneg _) (by positivity)
  have hel : ∀ k,‖link205 ν x.1 (0,k)-link205 ν t (0,k)‖ ≤ G*δ := fun k =>
    (hx k).trans (le_mul_of_one_le_left d.le (by linarith))
  have b : dist (hS ν b1 b2 g1 g2 x.1 x.2) (hS ν b1 b2 g1 g2 t x.2) ≤ ε/2 := by
    rw [dist_eq_norm]
    refine (tri_error hK.le (by positivity) (slink_cont p c1 b1).curry_right (slink_cont p c2 b2).curry_right
      (link_cont205 p).curry_right (slink_cont p c1 b1).curry_right (slink_cont p c2 b2).curry_right
      (link_cont205 p).curry_right (hb bd1 (by linarith) _ _) (hb bd2 (by linarith) _ _) (hl _)
      (hb bd1 (by linarith) _ _) (hb bd2 (by linarith) _ _) (hl _) (he bd1 (by linarith) hx1)
      (he bd2 (by linarith) hx2) hel x.2).trans_eq ?_
    have hG : G ≠ 0 := by positivity
    simp only [δ]; field_simp
  exact (add_lt_add_of_le_of_lt b hy).trans_eq (add_halves ε)

/-- The real part of `e^{itΩ(k)}h^S_t(k)`, as a complex number. -/
def oscS (ν : ℝ) (b1 b2 : Bool) (g1 g2 : SlabWave → ℂ) (t : ℝ) (k : SlabWave) : ℂ :=
  ((Complex.exp ((t*bareFrequency ν (0,k):ℝ)*Complex.I)*hS ν b1 b2 g1 g2 t k).re:ℂ)

/-- The continuous representative of one resonant pattern, `L^P(k)=\frac34∫_0^∞\Re(e^{itΩ}h^S_t)dt`. -/
def LS (ν : ℝ) (b1 b2 : Bool) (g1 g2 : SlabWave → ℂ) (k : SlabWave) :=
  (3/4:ℂ)*(∫ t in Ioi (0:ℝ),oscS ν b1 b2 g1 g2 t k)

def dampS (ν : ℝ) (b1 b2 : Bool) (g1 g2 : SlabWave → ℂ) (u : ℝ) (k : SlabWave) :=
  (3/4:ℂ)*(∫ t in Ioi (0:ℝ),(Real.exp (-u*t):ℂ)*oscS ν b1 b2 g1 g2 t k)

variable {f : SlabWave → ℂ}

section
variable (c1 : Continuous g1) (c2 : Continuous g2) (p1 : 0 ≤ G1) (p2 : 0 ≤ G2)
    (bd1 : ∀ k,‖g1 k‖ ≤ G1) (bd2 : ∀ k,‖g2 k‖ ≤ G2)
include p c1 c2 p1 p2 bd1 bd2

theorem oscS_cont : Continuous (fun x : ℝ × SlabWave => oscS ν b1 b2 g1 g2 x.1 x.2) := by
  have w : Continuous ω := (dispersion_cont ν).comp (continuous_const.prodMk continuous_id)
  exact Complex.continuous_ofReal.comp (Complex.continuous_re.comp
    ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_fst.mul (w.comp continuous_snd))).mul continuous_const)).mul
        (hS_cont p c1 c2 p1 p2 bd1 bd2)))

theorem majorantS :
    ∃ b : ℝ → ℝ,Integrable b μ₀ ∧ ∀ t,0<t → ∀ k,‖oscS ν b1 b2 g1 g2 t k‖≤b t := by
  obtain ⟨C,_,h⟩ := hS_decay (b1:=b1) (b2:=b2) p c1 c2 p1 p2 bd1 bd2
  refine ⟨_,(shifted_power (by norm_num : -(7:ℝ)/6 < -1)).const_mul C,fun t ht k => ?_⟩
  rw [oscS,Complex.norm_real,Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
  exact h t ht.le k

/-- **Continuity of the one-pattern representative.** -/
theorem LS_cont : Continuous (LS ν b1 b2 g1 g2) := by
  obtain ⟨b,i,h⟩ := majorantS (b1:=b1) (b2:=b2) p c1 c2 p1 p2 bd1 bd2
  have c := oscS_cont (b1:=b1) (b2:=b2) p c1 c2 p1 p2 bd1 bd2
  refine continuous_const.mul (continuous_of_dominated (bound:=b)
    (fun k => (c.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable) ?_ i ?_)
  · intro k
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact h t ht k
  · exact ae_of_all _ fun t => c.comp (continuous_const.prodMk continuous_id)

theorem dampS_test (c : Continuous f) {u : ℝ} (hu : 0<u) :
    Integrable (fun k => f k*dampS ν b1 b2 g1 g2 u k) waveLaw ∧
    (∫ k,f k*dampS ν b1 b2 g1 g2 u k ∂waveLaw)=
      (3/4:ℂ)*(∫ t in Ioi (0:ℝ),(Real.exp (-u*t):ℂ)*(∫ k,f k*oscS ν b1 b2 g1 g2 t k ∂waveLaw)) := by
  obtain ⟨b,i,h⟩ := majorantS (b1:=b1) (b2:=b2) p c1 c2 p1 p2 bd1 bd2
  let F := fun t k => (Real.exp (-u*t):ℂ)*(f k*oscS ν b1 b2 g1 g2 t k)
  have a : Continuous (Function.uncurry F) :=
    (show Continuous (fun z : ℝ × SlabWave => (Real.exp (-u*z.1):ℂ)) by fun_prop).mul
      ((c.comp continuous_snd).mul (oscS_cont p c1 c2 p1 p2 bd1 bd2))
  have j := c.integrable_of_hasCompactSupport (μ:=waveLaw) (HasCompactSupport.of_compactSpace _)
  have v : Integrable (Function.uncurry F) ((μ₀).prod waveLaw) := by
    refine (i.mul_prod j.norm).mono' a.aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ))))] with z hz
    simp only [Function.uncurry,F,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
    refine (mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu.le) hz.le))).trans ?_
    rw [mul_comm ‖f _‖]
    exact mul_le_mul_of_nonneg_right (h _ hz _) (norm_nonneg _)
  have e : (fun k => f k*dampS ν b1 b2 g1 g2 u k)=fun k => (3/4:ℂ)*(∫ t,F t k ∂μ₀) := by
    funext k
    simp only [dampS,F,←integral_const_mul]
    congr 1
    funext t
    ring
  rw [e,integral_const_mul,←integral_integral_swap v]
  refine ⟨v.integral_prod_right.const_mul _,?_⟩
  simp only [F,integral_const_mul]

end

/-- The real weight `f(k_0)g_1(k_1)g_2(k_2)/∏Ω^2`. -/
def wR (ν : ℝ) (f g1 g2 : SlabWave → ℝ) (k : FreeWaves) : ℝ :=
  f k.1*g1 k.2.1*g2 k.2.2/(bareFrequency ν (0,k.2.1)^2*bareFrequency ν (0,k.2.2)^2*
    bareFrequency ν (0,lastWave k)^2)

theorem wR_eq (f g1 g2 : SlabWave → ℝ) (k : FreeWaves) :
    (wR ν f g1 g2 k:ℂ)=wW ν (fun k => (f k.1:ℂ)*(g1 k.2.1:ℂ)*(g2 k.2.2:ℂ)) k := by
  simp only [wR,wW]; push_cast; ring

include p in
theorem wR_cont {f g1 g2 : SlabWave → ℝ} (c : Continuous f) (c1 : Continuous g1) (c2 : Continuous g2) :
    Continuous (wR ν f g1 g2) := by
  have h := wW_cont p (F:=fun k => (f k.1:ℂ)*(g1 k.2.1:ℂ)*(g2 k.2.2:ℂ))
    (((Complex.continuous_ofReal.comp (c.comp continuous_fst)).mul
      (Complex.continuous_ofReal.comp (c1.comp continuous_snd.fst))).mul
      (Complex.continuous_ofReal.comp (c2.comp continuous_snd.snd)))
  have e : wR ν f g1 g2=fun k => (wW ν (fun k => (f k.1:ℂ)*(g1 k.2.1:ℂ)*(g2 k.2.2:ℂ)) k).re := by
    funext k; rw [← wR_eq]; simp
  rw [e]; exact Complex.continuous_re.comp h

include p in
theorem expandS (f g1 g2 : SlabWave → ℝ) (t : ℝ) (k : FreeWaves) :
    ((Complex.exp ((t*ω k.1:ℝ)*Complex.I)*(f k.1:ℂ))*slink ν b1 (fun x => (g1 x:ℂ)) t (0,k.2.1)*
      slink ν b2 (fun x => (g2 x:ℂ)) t (0,k.2.2)*link205 ν t (0,lastWave k)).re=
      (1/2)*∑ b3 : Bool,Real.cos (t*wavePhase ν 0 k (signs208 (b1,b2,b3)))*wR ν f g1 g2 k := by
  set α := t*ω k.1+waveSign b1*t*ω k.2.1+waveSign b2*t*ω k.2.2
  set β := t*ω (lastWave k)
  have ph (b3 : Bool) : t*wavePhase ν 0 k (signs208 (b1,b2,b3))=α+waveSign b3*β := by
    simp [α,β,wavePhase,Fin.sum_univ_four,signs208,closedWaves,show waveSign true=1 from rfl]
    ring
  have nz (x : SlabWave) : (ω x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (bare_frequency_pos p _).ne'
  have ce : (Complex.exp ((t*ω k.1:ℝ)*Complex.I)*(f k.1:ℂ))*slink ν b1 (fun x => (g1 x:ℂ)) t (0,k.2.1)*
      slink ν b2 (fun x => (g2 x:ℂ)) t (0,k.2.2)*link205 ν t (0,lastWave k)=
      Complex.exp ((α:ℝ)*Complex.I)*((wR ν f g1 g2 k*Real.cos β:ℝ):ℂ) := by
    simp only [slink,sAmp,link_cos205 p,wR,α,β]
    push_cast
    rw [add_mul,add_mul,Complex.exp_add,Complex.exp_add]
    have := nz k.2.1; have := nz k.2.2; have := nz (lastWave k)
    field_simp
  rw [ce,Complex.re_mul_ofReal,Complex.exp_ofReal_mul_I_re,Fintype.sum_bool,ph,ph]
  clear_value α β
  simp only [show waveSign true=1 from rfl,show waveSign false=-1 from rfl,one_mul,neg_one_mul,
    ← sub_eq_add_neg]
  rw [Real.cos_add,Real.cos_sub]
  ring

theorem cbd {g : SlabWave → ℝ} {G : ℝ} (bd : ∀ k,|g k| ≤ G) : ∀ k,‖(g k:ℂ)‖ ≤ G := fun k => by
  rw [Complex.norm_real,Real.norm_eq_abs]; exact bd k

section
variable {f g1 g2 : SlabWave → ℝ} (c : Continuous f) (c1 : Continuous g1) (c2 : Continuous g2)
    {G1 G2 : ℝ} (p1 : 0 ≤ G1) (p2 : 0 ≤ G2) (bd1 : ∀ k,|g1 k| ≤ G1) (bd2 : ∀ k,|g2 k| ≤ G2)
include p c c1 c2 p1 p2 bd1 bd2

theorem timeS (t : ℝ) :
    (∫ k,(f k:ℂ)*oscS ν b1 b2 (fun x => (g1 x:ℂ)) (fun x => (g2 x:ℂ)) t k ∂waveLaw)=
      (1/2:ℂ)*∑ b3 : Bool,∫ k,(Real.cos (t*wavePhase ν 0 k (signs208 (b1,b2,b3))):ℂ)*
        (wR ν f g1 g2 k:ℂ) ∂freeLaw := by
  have w : Continuous ω := (dispersion_cont ν).comp (continuous_const.prodMk continuous_id)
  have cg1 : Continuous fun x => (g1 x:ℂ) := Complex.continuous_ofReal.comp c1
  have cg2 : Continuous fun x => (g2 x:ℂ) := Complex.continuous_ofReal.comp c2
  have ce : Continuous fun k : SlabWave => Complex.exp ((t*ω k:ℝ)*Complex.I) :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.mul w)).mul continuous_const)
  let F' := fun k : SlabWave => Complex.exp ((t*ω k:ℝ)*Complex.I)*(f k:ℂ)
  have cF : Continuous F' := ce.mul (Complex.continuous_ofReal.comp c)
  have q := tri_test (f:=F') cF (slink_cont p cg1 b1).curry_right (slink_cont p cg2 b2).curry_right
      (link_cont205 p).curry_right (by positivity) (by positivity) (by positivity : (0:ℝ) ≤ 1/ν^2)
      (slink_bound p (cbd bd1) b1 t)
      (slink_bound p (cbd bd2) b2 t) (link_bound205 p t)
  have hcont : Continuous fun k => F' k*hS ν b1 b2 (fun x => (g1 x:ℂ)) (fun x => (g2 x:ℂ)) t k :=
    cF.mul (hS_slice p cg1 cg2 p1 p2 (cbd bd1) (cbd bd2) t)
  have iZ := hcont.integrable_of_hasCompactSupport (μ:=waveLaw) (HasCompactSupport.of_compactSpace _)
  have cfree : Continuous fun k : FreeWaves => F' k.1*slink ν b1 (fun x => (g1 x:ℂ)) t (0,k.2.1)*
      slink ν b2 (fun x => (g2 x:ℂ)) t (0,k.2.2)*link205 ν t (0,lastWave k) :=
    (((cF.comp continuous_fst).mul ((slink_cont p cg1 b1).curry_right.comp continuous_snd.fst)).mul
      ((slink_cont p cg2 b2).curry_right.comp continuous_snd.snd)).mul
      ((link_cont205 p).curry_right.comp last_wave_cont)
  have iF := cfree.integrable_of_hasCompactSupport (μ:=freeLaw) (HasCompactSupport.of_compactSpace _)
  have e1 : (fun k => (f k:ℂ)*oscS ν b1 b2 (fun x => (g1 x:ℂ)) (fun x => (g2 x:ℂ)) t k)=
      fun k => (((F' k*hS ν b1 b2 (fun x => (g1 x:ℂ)) (fun x => (g2 x:ℂ)) t k).re:ℝ):ℂ) := by
    funext k
    simp only [oscS,F']
    rw [show Complex.exp ((t*ω k:ℝ)*Complex.I)*(f k:ℂ)*hS ν b1 b2 (fun x => (g1 x:ℂ)) (fun x => (g2 x:ℂ)) t k=
      (f k:ℂ)*(Complex.exp ((t*ω k:ℝ)*Complex.I)*hS ν b1 b2 (fun x => (g1 x:ℂ)) (fun x => (g2 x:ℂ)) t k) by ring,
      Complex.re_ofReal_mul]
    push_cast; ring
  rw [e1,integral_complex_ofReal,show (∫ x,(F' x*hS ν b1 b2 (fun x => (g1 x:ℂ)) (fun x => (g2 x:ℂ)) t x).re ∂waveLaw)=
    (∫ x,F' x*hS ν b1 b2 (fun x => (g1 x:ℂ)) (fun x => (g2 x:ℂ)) t x ∂waveLaw).re from integral_re iZ]
  have q' : (∫ k,F' k*hS ν b1 b2 (fun x => (g1 x:ℂ)) (fun x => (g2 x:ℂ)) t k ∂waveLaw)=
      ∫ k,F' k.1*slink ν b1 (fun x => (g1 x:ℂ)) t (0,k.2.1)*
        slink ν b2 (fun x => (g2 x:ℂ)) t (0,k.2.2)*link205 ν t (0,lastWave k) ∂freeLaw := q
  rw [q',show (∫ k,F' k.1*slink ν b1 (fun x => (g1 x:ℂ)) t (0,k.2.1)*
        slink ν b2 (fun x => (g2 x:ℂ)) t (0,k.2.2)*link205 ν t (0,lastWave k) ∂freeLaw).re=
      ∫ k,(F' k.1*slink ν b1 (fun x => (g1 x:ℂ)) t (0,k.2.1)*
        slink ν b2 (fun x => (g2 x:ℂ)) t (0,k.2.2)*link205 ν t (0,lastWave k)).re ∂freeLaw from
      (integral_re iF).symm]
  have e2 : (fun k : FreeWaves => (F' k.1*slink ν b1 (fun x => (g1 x:ℂ)) t (0,k.2.1)*
      slink ν b2 (fun x => (g2 x:ℂ)) t (0,k.2.2)*link205 ν t (0,lastWave k)).re)=
      fun k => (1/2)*∑ b3 : Bool,Real.cos (t*wavePhase ν 0 k (signs208 (b1,b2,b3)))*wR ν f g1 g2 k :=
    funext fun k => expandS p f g1 g2 t k
  rw [e2,integral_const_mul,integral_finset_sum]
  · push_cast
    congr 1
    refine Finset.sum_congr rfl fun b3 _ => ?_
    rw [← integral_complex_ofReal]; push_cast; rfl
  · intro b3 _
    exact ((Real.continuous_cos.comp (continuous_const.mul (wave_phase_cont ν 0 _))).mul
      (wR_cont p c c1 c2)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem eight_widthS {u : ℝ} (hu : 0<u) :
    (∫ k,(f k:ℂ)*dampS ν b1 b2 (fun x => (g1 x:ℂ)) (fun x => (g2 x:ℂ)) u k ∂waveLaw)=
      (3/8:ℂ)*∑ b3 : Bool,widthA ν (fun k => (wR ν f g1 g2 k:ℂ)) u (b1,b2,b3) := by
  have cg1 : Continuous fun x => (g1 x:ℂ) := Complex.continuous_ofReal.comp c1
  have cg2 : Continuous fun x => (g2 x:ℂ) := Complex.continuous_ofReal.comp c2
  have a : Continuous fun k => (wR ν f g1 g2 k:ℂ) := Complex.continuous_ofReal.comp (wR_cont p c c1 c2)
  have i := a.integrable_of_hasCompactSupport (μ:=freeLaw) (HasCompactSupport.of_compactSpace _)
  rw [(dampS_test (f:=fun k => (f k:ℂ)) p cg1 cg2 p1 p2 (cbd bd1) (cbd bd2)
    (Complex.continuous_ofReal.comp c) hu).2]
  simp_rw [timeS p c c1 c2 p1 p2 bd1 bd2,mul_left_comm (Complex.ofReal _) (1/2:ℂ),
    Finset.mul_sum _ _ (Complex.ofReal _)]
  rw [integral_const_mul,integral_finset_sum _ (fun s _ =>
    damped_average_integrable i (wave_phase_cont ν 0 (signs208 (b1,b2,s))) hu)]
  have z (s : Bool) := damped_average_eq i (wave_phase_cont ν 0 (signs208 (b1,b2,s))) hu
  simp only [z,widthA]
  ring

end

/-- The resonant pattern met by the signs `(σ_1,σ_2)` of the two weighted legs. -/
def patT : Bool → Bool → FreeWaves → FreeWaves
  | true,false => invertThird
  | false,true => fun k => swapIn (invertThird k)
  | false,false => fun k => lastIn (swapIn (invertThird k))
  | true,true => id

theorem patT_cont (b1 b2 : Bool) : Continuous (patT b1 b2) := by
  have ci : Continuous invertThird := by unfold invertThird; fun_prop
  have cs : Continuous swapIn := by unfold swapIn; fun_prop
  cases b1 <;> cases b2
  · exact lastIn_cont.comp (cs.comp ci)
  · exact cs.comp ci
  · exact ci
  · exact continuous_id

/-- `(σ_1,σ_2)=(+,+)` meets no resonant pattern. -/
def patOn (b1 b2 : Bool) : ℂ := if b1=true ∧ b2=true then 0 else 1

include p in
theorem width_pattern {A : FreeWaves → ℂ} (c : Continuous A) (b1 b2 : Bool) :
    Tendsto (fun u => (3/8:ℂ)*∑ b3 : Bool,widthA ν A u (b1,b2,b3)) (𝓝[>] 0)
      (𝓝 ((3*(π:ℂ)/8)*(patOn b1 b2*∫ k,A (patT b1 b2 k) ∂ρ))) := by
  have off (s : Signs208) (hs : signs208 s ∉ twoPairs) := offA p c hs
  have l2 : Tendsto (fun u => widthA ν A u (false,true,false)) (𝓝[>] 0)
      (𝓝 ((π:ℂ)*(∫ k,A (swapIn (invertThird k)) ∂ρ))) := by
    simp_rw [swapA]
    exact alignedA p (A:=A ∘ swapIn) (c.comp (by unfold swapIn; fun_prop))
  have l3 : Tendsto (fun u => widthA ν A u (false,false,true)) (𝓝[>] 0)
      (𝓝 ((π:ℂ)*(∫ k,A (lastIn (swapIn (invertThird k))) ∂ρ))) := by
    simp_rw [lastA,swapA]
    exact alignedA p (A:=A ∘ lastIn ∘ swapIn) ((c.comp lastIn_cont).comp (by unfold swapIn; fun_prop))
  simp only [Fintype.sum_bool]
  cases b1 <;> cases b2
  · convert ((l3.add (off (false,false,false) (by decide))).const_mul (3/8:ℂ)) using 2 <;>
      simp [patOn,patT] <;> ring
  · convert (((off (false,true,true) (by decide)).add l2).const_mul (3/8:ℂ)) using 2 <;>
      simp [patOn,patT] <;> ring
  · convert (((off (true,false,true) (by decide)).add (alignedA p c)).const_mul (3/8:ℂ)) using 2 <;>
      simp [patOn,patT] <;> ring
  · convert (((off (true,true,true) (by decide)).add (off (true,true,false) (by decide))).const_mul
      (3/8:ℂ)) using 2 <;> simp [patOn,patT]

section
variable (c1 : Continuous g1) (c2 : Continuous g2) (p1 : 0 ≤ G1) (p2 : 0 ≤ G2)
    (bd1 : ∀ k,‖g1 k‖ ≤ G1) (bd2 : ∀ k,‖g2 k‖ ≤ G2)
include p c1 c2 p1 p2 bd1 bd2

theorem uniformS :
    ∃ e : ℝ → ℝ,Tendsto e (𝓝[>] 0) (𝓝 0) ∧ ∀ u,0<u → ∀ k,
      ‖dampS ν b1 b2 g1 g2 u k-LS ν b1 b2 g1 g2 k‖≤e u := by
  obtain ⟨b,i,h⟩ := majorantS (b1:=b1) (b2:=b2) p c1 c2 p1 p2 bd1 bd2
  let d := fun u t : ℝ => Real.exp (-u*t)
  have a (u t : ℝ) (hu : 0<u) (ht : 0<t) : d u t≤1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu.le) ht.le)
  have j (u : ℝ) (hu : 0<u) : Integrable (fun t => d u t*b t) μ₀ := by
    refine i.norm.mono' ((show Continuous (d u) by unfold d; fun_prop).aestronglyMeasurable.mul
      i.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul,Real.norm_of_nonneg (show 0≤d u t from (Real.exp_pos _).le)]
    exact mul_le_of_le_one_left (norm_nonneg _) (a u t hu ht)
  have v : Tendsto (fun u => ∫ t,d u t*b t ∂μ₀) (𝓝[>] 0) (𝓝 (∫ t,b t ∂μ₀)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖b t‖) ?_ ?_ i.norm ?_
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact (j u hu).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with u hu
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_mul,Real.norm_of_nonneg (show 0≤d u t from (Real.exp_pos _).le)]
      exact mul_le_of_le_one_left (norm_nonneg _) (a u t hu ht)
    · filter_upwards with t
      have c : Continuous (fun u => d u t*b t) := by unfold d; fun_prop
      simpa [d] using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  refine ⟨fun u => 3/4*((∫ t,b t ∂μ₀)-(∫ t,d u t*b t ∂μ₀)),?_,fun u hu k => ?_⟩
  · simpa only [sub_self,mul_zero] using ((tendsto_const_nhds (x:=∫ t,b t ∂μ₀)).sub v).const_mul (3/4:ℝ)
  let F := fun t => oscS ν b1 b2 g1 g2 t k
  have c : Continuous F := (oscS_cont (b1:=b1) (b2:=b2) p c1 c2 p1 p2 bd1 bd2).curry_left
  have m : Integrable F μ₀ := i.mono' c.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => h t ht k)
  have n : Integrable (fun t => (d u t:ℂ)*F t) μ₀ := by
    refine m.norm.mono' (show Continuous (fun t => (d u t:ℂ)*F t) by unfold d; fun_prop).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (show 0≤d u t from (Real.exp_pos _).le)]
    exact mul_le_of_le_one_left (norm_nonneg _) (a u t hu ht)
  dsimp only
  rw [LS,dampS,←mul_sub,norm_mul,show ‖(3/4:ℂ)‖=(3/4:ℝ) by norm_num,
    ←integral_sub n m,←integral_sub (f:=b) (g:=fun t => d u t*b t) i (j u hu)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine norm_integral_le_of_norm_le (i.sub (j u hu)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change ‖(d u t:ℂ)*F t-F t‖≤b t-d u t*b t
  rw [norm_sub_rev,show F t-(d u t:ℂ)*F t=((1-d u t:ℝ):ℂ)*F t by push_cast; ring,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr (a u t hu ht)),show b t-d u t*b t=(1-d u t)*b t by ring]
  exact mul_le_mul_of_nonneg_left (h t ht k) (sub_nonneg.mpr (a u t hu ht))

end

section
variable {f g1 g2 : SlabWave → ℝ} (c : Continuous f) (c1 : Continuous g1) (c2 : Continuous g2)
    {G1 G2 : ℝ} (p1 : 0 ≤ G1) (p2 : 0 ≤ G2) (bd1 : ∀ k,|g1 k| ≤ G1) (bd2 : ∀ k,|g2 k| ≤ G2)
include p c c1 c2 p1 p2 bd1 bd2

/-- **The one-pattern weighted `λ`-identity**: for the signs `(σ_1,σ_2)` of the weighted legs,
`∫fL^P=\frac{3π}8∫f(k_0)g_1g_2/∏Ω^2∘T_P\,dρ` on the single resonant pattern `T_P` they meet (zero for
`(+,+)`). -/
theorem LS_test (b1 b2 : Bool) :
    (∫ k,(f k:ℂ)*LS ν b1 b2 (fun x => (g1 x:ℂ)) (fun x => (g2 x:ℂ)) k ∂waveLaw)=
      (3*(π:ℂ)/8)*(patOn b1 b2*∫ k,(wR ν f g1 g2 (patT b1 b2 k):ℂ) ∂ρ) := by
  have cg1 : Continuous fun x => (g1 x:ℂ) := Complex.continuous_ofReal.comp c1
  have cg2 : Continuous fun x => (g2 x:ℂ) := Complex.continuous_ofReal.comp c2
  have cf : Continuous fun k => (f k:ℂ) := Complex.continuous_ofReal.comp c
  have a := cf.integrable_of_hasCompactSupport (μ:=waveLaw) (HasCompactSupport.of_compactSpace _)
  have b : Integrable (fun k => (f k:ℂ)*LS ν b1 b2 (fun x => (g1 x:ℂ)) (fun x => (g2 x:ℂ)) k) waveLaw :=
    (cf.mul (LS_cont p cg1 cg2 p1 p2 (cbd bd1) (cbd bd2))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  obtain ⟨e,t,h⟩ := uniformS (b1:=b1) (b2:=b2) p cg1 cg2 p1 p2 (cbd bd1) (cbd bd2)
  have cA : Continuous fun k => (wR ν f g1 g2 k:ℂ) := Complex.continuous_ofReal.comp (wR_cont p c c1 c2)
  refine tendsto_nhds_unique (f:=fun u => ∫ k,(f k:ℂ)*dampS ν b1 b2 (fun x => (g1 x:ℂ)) (fun x => (g2 x:ℂ)) u k ∂waveLaw)
    (l:=𝓝[>] 0) ?_ ((width_pattern p cA b1 b2).congr' ?_)
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have q := t.const_mul (∫ k,‖(f k:ℂ)‖ ∂waveLaw)
    rw [mul_zero] at q
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ q
    filter_upwards [self_mem_nhdsWithin] with u (hu : 0<u)
    rw [←integral_sub (dampS_test (f:=fun k => (f k:ℂ)) p cg1 cg2 p1 p2 (cbd bd1) (cbd bd2) cf hu).1 b,
      ←integral_mul_const]
    refine norm_integral_le_of_norm_le (a.norm.mul_const _) (Eventually.of_forall fun k => ?_)
    rw [←mul_sub,norm_mul]
    exact mul_le_mul_of_nonneg_left (h u hu k) (norm_nonneg _)
  · filter_upwards [self_mem_nhdsWithin] with u hu
    exact (eight_widthS p c c1 c2 p1 p2 bd1 bd2 hu).symm

end

end
end SlabHeat3D.EulerSum
