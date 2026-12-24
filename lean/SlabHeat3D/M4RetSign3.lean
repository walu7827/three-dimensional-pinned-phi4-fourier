import SlabHeat3D.M4RetSign
import SlabHeat3D.BareWeightedKernel

/-!
# M4: the weighted return with three weighted legs, one sign pattern at a time

directional.tex, end of the proof of le:dir-return: "the diagonal real part is now the half-line
integral of a convolution of three weighted amplitudes `∑_σa_σe^{iσtΩ}/(2Ω²)`; the dispersive
bound gives an integrable tail, and removing the width as in le:lambda gives eq:dir-J". Here all
three legs carry signed weighted amplitudes `g_ie^{iσ_itΩ}/Ω²` with fixed signs `σ_1,σ_2,σ_3`
(`M4RetSign` kept the third leg bare). The dispersive bound is used on the third leg only, as the
hypothesis `hd3` (its Fourier coefficients decay like `(1+t)^{-7/6}`); the two others are paid in
`ℓ²`. The real part of the outer mode `e^{itΩ(k_0)}` times the product is the cosine of one
four-wave phase; the pattern is resonant exactly for the three sign triples with one `+`.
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

/-- The signed weighted `h_t` with three weighted legs. -/
def hT (ν : ℝ) (b1 b2 b3 : Bool) (g1 g2 g3 : SlabWave → ℂ) (t : ℝ) (k : SlabWave) :=
  triSum (slink ν b1 g1 t) (slink ν b2 g2 t) (slink ν b3 g3 t) k

variable {g1 g2 g3 : SlabWave → ℂ} {G1 G2 G3 : ℝ} {b1 b2 b3 : Bool}

/-- The dispersive bound on the third weighted leg. -/
def LegDecay (ν : ℝ) (b : Bool) (g : SlabWave → ℂ) : Prop :=
  ∃ C : ℝ,0<C ∧ ∀ t : ℝ,0 ≤ t → ∀ h,‖localCoefficient (slink ν b g t) 0 h‖ ≤ C*(1+t)^(-(7:ℝ)/6)

include p in
theorem hT_decay (c1 : Continuous g1) (c2 : Continuous g2) (p1 : 0 ≤ G1) (p2 : 0 ≤ G2)
    (bd1 : ∀ k,‖g1 k‖ ≤ G1) (bd2 : ∀ k,‖g2 k‖ ≤ G2) (hd3 : LegDecay ν b3 g3) :
    ∃ C : ℝ,0<C ∧ ∀ t : ℝ,0 ≤ t → ∀ k,‖hT ν b1 b2 b3 g1 g2 g3 t k‖ ≤ C*(1+t)^(-(7:ℝ)/6) := by
  obtain ⟨D,d,a⟩ := hd3
  set Q := ((G1*(1/ν^2))^2+(G2*(1/ν^2))^2)/2
  refine ⟨D*Q+1,by positivity,fun t ht k => ?_⟩
  have hr : 0 ≤ (1+t)^(-(7:ℝ)/6) := Real.rpow_nonneg (by linarith) _
  have := tri_bound (slink_cont p c1 b1).curry_right (slink_cont p c2 b2).curry_right (by positivity)
    (by positivity) (slink_bound p bd1 b1 t) (slink_bound p bd2 b2 t) (by positivity) (a t ht) k
  rw [hT]
  calc _ ≤ D*(1+t)^(-(7:ℝ)/6)*Q := this
    _=(D*Q)*(1+t)^(-(7:ℝ)/6) := by ring
    _ ≤ _ := by nlinarith

include p in
theorem hT_slice (c1 : Continuous g1) (c2 : Continuous g2) (c3 : Continuous g3) (p1 : 0 ≤ G1) (p2 : 0 ≤ G2)
    (p3 : 0 ≤ G3) (bd1 : ∀ k,‖g1 k‖ ≤ G1) (bd2 : ∀ k,‖g2 k‖ ≤ G2) (bd3 : ∀ k,‖g3 k‖ ≤ G3) (t : ℝ) :
    Continuous (hT ν b1 b2 b3 g1 g2 g3 t) := by
  have cl : Continuous fun k : SlabWave => slink ν b3 g3 t (0,k) := (slink_cont p c3 b3).curry_right
  have s := (tri_summable (slink_cont p c1 b1).curry_right (slink_cont p c2 b2).curry_right (by positivity)
    (by positivity) (slink_bound p bd1 b1 t) (slink_bound p bd2 b2 t) (by positivity : (0:ℝ) ≤ G3*(1/ν^2))
    (coeff_bound205 cl (by positivity) (slink_bound p bd3 b3 t)) 0).norm
  unfold hT triSum
  apply continuous_tsum _ s
  · intro h k
    simp only [norm_mul (stepWave _ _),wave_unit205,one_mul,le_refl]
  · intro h
    unfold stepWave
    fun_prop

include p in
/-- **Joint continuity of the three-weight `h_t`.** -/
theorem hT_cont (c1 : Continuous g1) (c2 : Continuous g2) (c3 : Continuous g3) (p1 : 0 ≤ G1) (p2 : 0 ≤ G2)
    (p3 : 0 ≤ G3) (bd1 : ∀ k,‖g1 k‖ ≤ G1) (bd2 : ∀ k,‖g2 k‖ ≤ G2) (bd3 : ∀ k,‖g3 k‖ ≤ G3) :
    Continuous fun x : ℝ × SlabWave => hT ν b1 b2 b3 g1 g2 g3 x.1 x.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t,k⟩
  apply Metric.tendsto_nhds.mpr
  intro ε he
  set G := G1+G2+G3+1
  set K := G*(1/ν^2)
  have hK : 0<K := by positivity
  set δ := ε/2/(3*K^2)/G
  have d : 0<δ := by positivity
  have u : Tendsto Prod.fst (𝓝 (t,k)) (𝓝 t) := continuous_fst.continuousAt
  have v : Tendsto (fun x : ℝ × SlabWave => hT ν b1 b2 b3 g1 g2 g3 t x.2) (𝓝 (t,k))
      (𝓝 (hT ν b1 b2 b3 g1 g2 g3 t k)) :=
    ((hT_slice p c1 c2 c3 p1 p2 p3 bd1 bd2 bd3 t).comp continuous_snd).continuousAt
  filter_upwards [u.eventually (near_cont (sAmp_cont p b3) t d),u.eventually (near_cont (sAmp_cont p b1) t d),
    u.eventually (near_cont (sAmp_cont p b2) t d),
    Metric.tendsto_nhds.mp v (ε/2) (by positivity)] with x hx3 hx1 hx2 hy
  refine (dist_triangle _ (hT ν b1 b2 b3 g1 g2 g3 t x.2) _).trans_lt ?_
  have hb : ∀ {g : SlabWave → ℂ} {Gg : ℝ},(∀ k,‖g k‖ ≤ Gg) → Gg ≤ G → ∀ b s k,‖slink ν b g s (0,k)‖ ≤ K :=
    fun bg hG b s k => (slink_bound p bg b s k).trans
      (mul_le_mul_of_nonneg_right hG (by positivity))
  have he : ∀ {g : SlabWave → ℂ} {Gg : ℝ} {b : Bool},(∀ k,‖g k‖ ≤ Gg) → Gg ≤ G →
      (∀ k,‖sAmp ν b (x.1,k)-sAmp ν b (t,k)‖ ≤ δ) → ∀ k,
      ‖slink ν b g x.1 (0,k)-slink ν b g t (0,k)‖ ≤ G*δ := fun bg hG hn k => by
    rw [slink,slink,← mul_sub,norm_mul]
    exact mul_le_mul ((bg k).trans hG) (hn k) (norm_nonneg _) (by positivity)
  have b : dist (hT ν b1 b2 b3 g1 g2 g3 x.1 x.2) (hT ν b1 b2 b3 g1 g2 g3 t x.2) ≤ ε/2 := by
    rw [dist_eq_norm]
    refine (tri_error hK.le (by positivity) (slink_cont p c1 b1).curry_right (slink_cont p c2 b2).curry_right
      (slink_cont p c3 b3).curry_right (slink_cont p c1 b1).curry_right (slink_cont p c2 b2).curry_right
      (slink_cont p c3 b3).curry_right (hb bd1 (by linarith) _ _) (hb bd2 (by linarith) _ _)
      (hb bd3 (by linarith) _ _)
      (hb bd1 (by linarith) _ _) (hb bd2 (by linarith) _ _) (hb bd3 (by linarith) _ _) (he bd1 (by linarith) hx1)
      (he bd2 (by linarith) hx2) (he bd3 (by linarith) hx3) x.2).trans_eq ?_
    have hG : G ≠ 0 := by positivity
    simp only [δ]; field_simp
  exact (add_lt_add_of_le_of_lt b hy).trans_eq (add_halves ε)

/-- The real part of `e^{itΩ(k)}h^T_t(k)`, as a complex number. -/
def oscT (ν : ℝ) (b1 b2 b3 : Bool) (g1 g2 g3 : SlabWave → ℂ) (t : ℝ) (k : SlabWave) : ℂ :=
  ((Complex.exp ((t*bareFrequency ν (0,k):ℝ)*Complex.I)*hT ν b1 b2 b3 g1 g2 g3 t k).re:ℂ)

/-- The continuous representative of one sign pattern, `L^σ(k)=\frac38∫_0^∞\Re(e^{itΩ}h^T_t)dt`. -/
def LT (ν : ℝ) (b1 b2 b3 : Bool) (g1 g2 g3 : SlabWave → ℂ) (k : SlabWave) :=
  (3/8:ℂ)*(∫ t in Ioi (0:ℝ),oscT ν b1 b2 b3 g1 g2 g3 t k)

def dampT (ν : ℝ) (b1 b2 b3 : Bool) (g1 g2 g3 : SlabWave → ℂ) (u : ℝ) (k : SlabWave) :=
  (3/8:ℂ)*(∫ t in Ioi (0:ℝ),(Real.exp (-u*t):ℂ)*oscT ν b1 b2 b3 g1 g2 g3 t k)

variable {f : SlabWave → ℂ}

section
variable (c1 : Continuous g1) (c2 : Continuous g2) (c3 : Continuous g3) (p1 : 0 ≤ G1) (p2 : 0 ≤ G2)
    (p3 : 0 ≤ G3) (bd1 : ∀ k,‖g1 k‖ ≤ G1) (bd2 : ∀ k,‖g2 k‖ ≤ G2) (bd3 : ∀ k,‖g3 k‖ ≤ G3)
    (hd3 : LegDecay ν b3 g3)
include p c1 c2 c3 p1 p2 p3 bd1 bd2 bd3

theorem oscT_cont : Continuous (fun x : ℝ × SlabWave => oscT ν b1 b2 b3 g1 g2 g3 x.1 x.2) := by
  have w : Continuous ω := (dispersion_cont ν).comp (continuous_const.prodMk continuous_id)
  exact Complex.continuous_ofReal.comp (Complex.continuous_re.comp
    ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_fst.mul (w.comp continuous_snd))).mul continuous_const)).mul
        (hT_cont p c1 c2 c3 p1 p2 p3 bd1 bd2 bd3)))

include hd3

theorem majorantT :
    ∃ b : ℝ → ℝ,Integrable b μ₀ ∧ ∀ t,0<t → ∀ k,‖oscT ν b1 b2 b3 g1 g2 g3 t k‖≤b t := by
  obtain ⟨C,_,h⟩ := hT_decay (b1:=b1) (b2:=b2) p c1 c2 p1 p2 bd1 bd2 hd3
  refine ⟨_,(shifted_power (by norm_num : -(7:ℝ)/6 < -1)).const_mul C,fun t ht k => ?_⟩
  rw [oscT,Complex.norm_real,Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
  exact h t ht.le k

/-- **Continuity of the one-pattern representative.** -/
theorem LT_cont : Continuous (LT ν b1 b2 b3 g1 g2 g3) := by
  obtain ⟨b,i,h⟩ := majorantT p c1 c2 c3 p1 p2 p3 bd1 bd2 bd3 hd3 (b1:=b1) (b2:=b2)
  have c := oscT_cont (b1:=b1) (b2:=b2) (b3:=b3) p c1 c2 c3 p1 p2 p3 bd1 bd2 bd3
  refine continuous_const.mul (continuous_of_dominated (bound:=b)
    (fun k => (c.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable) ?_ i ?_)
  · intro k
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact h t ht k
  · exact ae_of_all _ fun t => c.comp (continuous_const.prodMk continuous_id)

theorem dampT_test (c : Continuous f) {u : ℝ} (hu : 0<u) :
    Integrable (fun k => f k*dampT ν b1 b2 b3 g1 g2 g3 u k) waveLaw ∧
    (∫ k,f k*dampT ν b1 b2 b3 g1 g2 g3 u k ∂waveLaw)=
      (3/8:ℂ)*(∫ t in Ioi (0:ℝ),(Real.exp (-u*t):ℂ)*(∫ k,f k*oscT ν b1 b2 b3 g1 g2 g3 t k ∂waveLaw)) := by
  obtain ⟨b,i,h⟩ := majorantT p c1 c2 c3 p1 p2 p3 bd1 bd2 bd3 hd3 (b1:=b1) (b2:=b2)
  let F := fun t k => (Real.exp (-u*t):ℂ)*(f k*oscT ν b1 b2 b3 g1 g2 g3 t k)
  have a : Continuous (Function.uncurry F) :=
    (show Continuous (fun z : ℝ × SlabWave => (Real.exp (-u*z.1):ℂ)) by fun_prop).mul
      ((c.comp continuous_snd).mul (oscT_cont p c1 c2 c3 p1 p2 p3 bd1 bd2 bd3))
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
  have e : (fun k => f k*dampT ν b1 b2 b3 g1 g2 g3 u k)=fun k => (3/8:ℂ)*(∫ t,F t k ∂μ₀) := by
    funext k
    simp only [dampT,F,←integral_const_mul]
    congr 1
    funext t
    ring
  rw [e,integral_const_mul,←integral_integral_swap v]
  refine ⟨v.integral_prod_right.const_mul _,?_⟩
  simp only [F,integral_const_mul]

theorem uniformT :
    ∃ e : ℝ → ℝ,Tendsto e (𝓝[>] 0) (𝓝 0) ∧ ∀ u,0<u → ∀ k,
      ‖dampT ν b1 b2 b3 g1 g2 g3 u k-LT ν b1 b2 b3 g1 g2 g3 k‖≤e u := by
  obtain ⟨b,i,h⟩ := majorantT p c1 c2 c3 p1 p2 p3 bd1 bd2 bd3 hd3 (b1:=b1) (b2:=b2)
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
  refine ⟨fun u => 3/8*((∫ t,b t ∂μ₀)-(∫ t,d u t*b t ∂μ₀)),?_,fun u hu k => ?_⟩
  · simpa only [sub_self,mul_zero] using ((tendsto_const_nhds (x:=∫ t,b t ∂μ₀)).sub v).const_mul (3/8:ℝ)
  let F := fun t => oscT ν b1 b2 b3 g1 g2 g3 t k
  have c : Continuous F := (oscT_cont (b1:=b1) (b2:=b2) (b3:=b3) p c1 c2 c3 p1 p2 p3 bd1 bd2 bd3).curry_left
  have m : Integrable F μ₀ := i.mono' c.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => h t ht k)
  have n : Integrable (fun t => (d u t:ℂ)*F t) μ₀ := by
    refine m.norm.mono' (show Continuous (fun t => (d u t:ℂ)*F t) by unfold d; fun_prop).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (show 0≤d u t from (Real.exp_pos _).le)]
    exact mul_le_of_le_one_left (norm_nonneg _) (a u t hu ht)
  dsimp only
  rw [LT,dampT,←mul_sub,norm_mul,show ‖(3/8:ℂ)‖=(3/8:ℝ) by norm_num,
    ←integral_sub n m,←integral_sub (f:=b) (g:=fun t => d u t*b t) i (j u hu)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine norm_integral_le_of_norm_le (i.sub (j u hu)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change ‖(d u t:ℂ)*F t-F t‖≤b t-d u t*b t
  rw [norm_sub_rev,show F t-(d u t:ℂ)*F t=((1-d u t:ℝ):ℂ)*F t by push_cast; ring,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr (a u t hu ht)),show b t-d u t*b t=(1-d u t)*b t by ring]
  exact mul_le_mul_of_nonneg_left (h t ht k) (sub_nonneg.mpr (a u t hu ht))

end

/-- The real weight `f(k_0)g_1(k_1)g_2(k_2)g_3(k_3)/∏Ω^2`. -/
def wT (ν : ℝ) (f g1 g2 g3 : SlabWave → ℝ) (k : FreeWaves) : ℝ :=
  f k.1*g1 k.2.1*g2 k.2.2*g3 (lastWave k)/(bareFrequency ν (0,k.2.1)^2*bareFrequency ν (0,k.2.2)^2*
    bareFrequency ν (0,lastWave k)^2)

include p in
theorem wT_cont {f g1 g2 g3 : SlabWave → ℝ} (c : Continuous f) (c1 : Continuous g1) (c2 : Continuous g2)
    (c3 : Continuous g3) : Continuous (wT ν f g1 g2 g3) := by
  have w : Continuous ω := (dispersion_cont ν).comp (continuous_const.prodMk continuous_id)
  refine ((((c.comp continuous_fst).mul (c1.comp continuous_snd.fst)).mul (c2.comp continuous_snd.snd)).mul
    (c3.comp last_wave_cont)).div ((((w.comp continuous_snd.fst).pow 2).mul ((w.comp continuous_snd.snd).pow 2)).mul
      ((w.comp last_wave_cont).pow 2)) fun k => ?_
  have b (x : SlabWave) : ω x ≠ 0 := (bare_frequency_pos p _).ne'
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (b _)) (pow_ne_zero _ (b _))) (pow_ne_zero _ (b _))

include p in
theorem expandT (f g1 g2 g3 : SlabWave → ℝ) (t : ℝ) (k : FreeWaves) :
    ((Complex.exp ((t*ω k.1:ℝ)*Complex.I)*(f k.1:ℂ))*slink ν b1 (fun x => (g1 x:ℂ)) t (0,k.2.1)*
      slink ν b2 (fun x => (g2 x:ℂ)) t (0,k.2.2)*slink ν b3 (fun x => (g3 x:ℂ)) t (0,lastWave k)).re=
      Real.cos (t*wavePhase ν 0 k (signs208 (b1,b2,b3)))*wT ν f g1 g2 g3 k := by
  set α := t*ω k.1+waveSign b1*t*ω k.2.1+waveSign b2*t*ω k.2.2+waveSign b3*t*ω (lastWave k)
  have ph : t*wavePhase ν 0 k (signs208 (b1,b2,b3))=α := by
    simp [α,wavePhase,Fin.sum_univ_four,signs208,closedWaves,show waveSign true=1 from rfl]
    ring
  have nz (x : SlabWave) : (ω x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (bare_frequency_pos p _).ne'
  have ce : (Complex.exp ((t*ω k.1:ℝ)*Complex.I)*(f k.1:ℂ))*slink ν b1 (fun x => (g1 x:ℂ)) t (0,k.2.1)*
      slink ν b2 (fun x => (g2 x:ℂ)) t (0,k.2.2)*slink ν b3 (fun x => (g3 x:ℂ)) t (0,lastWave k)=
      Complex.exp ((α:ℝ)*Complex.I)*((wT ν f g1 g2 g3 k:ℝ):ℂ) := by
    simp only [slink,sAmp,wT,α]
    push_cast
    rw [add_mul,add_mul,add_mul,Complex.exp_add,Complex.exp_add,Complex.exp_add]
    have := nz k.2.1; have := nz k.2.2; have := nz (lastWave k)
    field_simp
  rw [ce,Complex.re_mul_ofReal,Complex.exp_ofReal_mul_I_re,ph]

section
variable {f g1 g2 g3 : SlabWave → ℝ} (c : Continuous f) (c1 : Continuous g1) (c2 : Continuous g2)
    (c3 : Continuous g3) {G1 G2 G3 : ℝ} (p1 : 0 ≤ G1) (p2 : 0 ≤ G2) (p3 : 0 ≤ G3) (bd1 : ∀ k,|g1 k| ≤ G1)
    (bd2 : ∀ k,|g2 k| ≤ G2) (bd3 : ∀ k,|g3 k| ≤ G3)
include p c c1 c2 c3 p1 p2 p3 bd1 bd2 bd3

theorem timeT (t : ℝ) :
    (∫ k,(f k:ℂ)*oscT ν b1 b2 b3 (fun x => (g1 x:ℂ)) (fun x => (g2 x:ℂ)) (fun x => (g3 x:ℂ)) t k ∂waveLaw)=
      ∫ k,(Real.cos (t*wavePhase ν 0 k (signs208 (b1,b2,b3))):ℂ)*(wT ν f g1 g2 g3 k:ℂ) ∂freeLaw := by
  have w : Continuous ω := (dispersion_cont ν).comp (continuous_const.prodMk continuous_id)
  have cg1 : Continuous fun x => (g1 x:ℂ) := Complex.continuous_ofReal.comp c1
  have cg2 : Continuous fun x => (g2 x:ℂ) := Complex.continuous_ofReal.comp c2
  have cg3 : Continuous fun x => (g3 x:ℂ) := Complex.continuous_ofReal.comp c3
  have ce : Continuous fun k : SlabWave => Complex.exp ((t*ω k:ℝ)*Complex.I) :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.mul w)).mul continuous_const)
  let F' := fun k : SlabWave => Complex.exp ((t*ω k:ℝ)*Complex.I)*(f k:ℂ)
  have cF : Continuous F' := ce.mul (Complex.continuous_ofReal.comp c)
  have q := tri_test (f:=F') cF (slink_cont p cg1 b1).curry_right (slink_cont p cg2 b2).curry_right
      (slink_cont p cg3 b3).curry_right (by positivity) (by positivity) (by positivity : (0:ℝ) ≤ G3*(1/ν^2))
      (slink_bound p (cbd bd1) b1 t) (slink_bound p (cbd bd2) b2 t) (slink_bound p (cbd bd3) b3 t)
  have hcont : Continuous fun k => F' k*hT ν b1 b2 b3 (fun x => (g1 x:ℂ)) (fun x => (g2 x:ℂ))
      (fun x => (g3 x:ℂ)) t k :=
    cF.mul (hT_slice p cg1 cg2 cg3 p1 p2 p3 (cbd bd1) (cbd bd2) (cbd bd3) t)
  have iZ := hcont.integrable_of_hasCompactSupport (μ:=waveLaw) (HasCompactSupport.of_compactSpace _)
  have cfree : Continuous fun k : FreeWaves => F' k.1*slink ν b1 (fun x => (g1 x:ℂ)) t (0,k.2.1)*
      slink ν b2 (fun x => (g2 x:ℂ)) t (0,k.2.2)*slink ν b3 (fun x => (g3 x:ℂ)) t (0,lastWave k) :=
    (((cF.comp continuous_fst).mul ((slink_cont p cg1 b1).curry_right.comp continuous_snd.fst)).mul
      ((slink_cont p cg2 b2).curry_right.comp continuous_snd.snd)).mul
      ((slink_cont p cg3 b3).curry_right.comp last_wave_cont)
  have iF := cfree.integrable_of_hasCompactSupport (μ:=freeLaw) (HasCompactSupport.of_compactSpace _)
  have e1 : (fun k => (f k:ℂ)*oscT ν b1 b2 b3 (fun x => (g1 x:ℂ)) (fun x => (g2 x:ℂ)) (fun x => (g3 x:ℂ)) t k)=
      fun k => (((F' k*hT ν b1 b2 b3 (fun x => (g1 x:ℂ)) (fun x => (g2 x:ℂ)) (fun x => (g3 x:ℂ)) t k).re:ℝ):ℂ) := by
    funext k
    simp only [oscT,F']
    rw [show Complex.exp ((t*ω k:ℝ)*Complex.I)*(f k:ℂ)*hT ν b1 b2 b3 (fun x => (g1 x:ℂ)) (fun x => (g2 x:ℂ))
        (fun x => (g3 x:ℂ)) t k=
      (f k:ℂ)*(Complex.exp ((t*ω k:ℝ)*Complex.I)*hT ν b1 b2 b3 (fun x => (g1 x:ℂ)) (fun x => (g2 x:ℂ))
        (fun x => (g3 x:ℂ)) t k) by ring,
      Complex.re_ofReal_mul]
    push_cast; ring
  rw [e1,integral_complex_ofReal,show (∫ x,(F' x*hT ν b1 b2 b3 (fun x => (g1 x:ℂ)) (fun x => (g2 x:ℂ))
      (fun x => (g3 x:ℂ)) t x).re ∂waveLaw)=
    (∫ x,F' x*hT ν b1 b2 b3 (fun x => (g1 x:ℂ)) (fun x => (g2 x:ℂ)) (fun x => (g3 x:ℂ)) t x ∂waveLaw).re
      from integral_re iZ]
  have q' : (∫ k,F' k*hT ν b1 b2 b3 (fun x => (g1 x:ℂ)) (fun x => (g2 x:ℂ)) (fun x => (g3 x:ℂ)) t k ∂waveLaw)=
      ∫ k,F' k.1*slink ν b1 (fun x => (g1 x:ℂ)) t (0,k.2.1)*
        slink ν b2 (fun x => (g2 x:ℂ)) t (0,k.2.2)*slink ν b3 (fun x => (g3 x:ℂ)) t (0,lastWave k) ∂freeLaw := q
  rw [q',show (∫ k,F' k.1*slink ν b1 (fun x => (g1 x:ℂ)) t (0,k.2.1)*
        slink ν b2 (fun x => (g2 x:ℂ)) t (0,k.2.2)*slink ν b3 (fun x => (g3 x:ℂ)) t (0,lastWave k) ∂freeLaw).re=
      ∫ k,(F' k.1*slink ν b1 (fun x => (g1 x:ℂ)) t (0,k.2.1)*
        slink ν b2 (fun x => (g2 x:ℂ)) t (0,k.2.2)*slink ν b3 (fun x => (g3 x:ℂ)) t (0,lastWave k)).re ∂freeLaw from
      (integral_re iF).symm]
  have e2 : (fun k : FreeWaves => (F' k.1*slink ν b1 (fun x => (g1 x:ℂ)) t (0,k.2.1)*
      slink ν b2 (fun x => (g2 x:ℂ)) t (0,k.2.2)*slink ν b3 (fun x => (g3 x:ℂ)) t (0,lastWave k)).re)=
      fun k => Real.cos (t*wavePhase ν 0 k (signs208 (b1,b2,b3)))*wT ν f g1 g2 g3 k :=
    funext fun k => expandT p f g1 g2 g3 t k
  rw [e2,← integral_complex_ofReal]
  push_cast; rfl

theorem widthT (hd3 : LegDecay ν b3 (fun x => (g3 x:ℂ))) {u : ℝ} (hu : 0<u) :
    (∫ k,(f k:ℂ)*dampT ν b1 b2 b3 (fun x => (g1 x:ℂ)) (fun x => (g2 x:ℂ)) (fun x => (g3 x:ℂ)) u k ∂waveLaw)=
      (3/8:ℂ)*widthA ν (fun k => (wT ν f g1 g2 g3 k:ℂ)) u (b1,b2,b3) := by
  have cg1 : Continuous fun x => (g1 x:ℂ) := Complex.continuous_ofReal.comp c1
  have cg2 : Continuous fun x => (g2 x:ℂ) := Complex.continuous_ofReal.comp c2
  have cg3 : Continuous fun x => (g3 x:ℂ) := Complex.continuous_ofReal.comp c3
  have a : Continuous fun k => (wT ν f g1 g2 g3 k:ℂ) := Complex.continuous_ofReal.comp (wT_cont p c c1 c2 c3)
  have i := a.integrable_of_hasCompactSupport (μ:=freeLaw) (HasCompactSupport.of_compactSpace _)
  rw [(dampT_test (f:=fun k => (f k:ℂ)) p cg1 cg2 cg3 p1 p2 p3 (cbd bd1) (cbd bd2) (cbd bd3) hd3
    (Complex.continuous_ofReal.comp c) hu).2]
  simp_rw [timeT p c c1 c2 c3 p1 p2 p3 bd1 bd2 bd3]
  rw [damped_average_eq i (wave_phase_cont ν 0 (signs208 (b1,b2,b3))) hu]
  rfl

end

/-- The resonant pattern met by the signs `(σ_1,σ_2,σ_3)` of the three weighted legs. -/
def patT3 : Bool → Bool → Bool → FreeWaves → FreeWaves
  | true,false,false => invertThird
  | false,true,false => fun k => swapIn (invertThird k)
  | false,false,true => fun k => lastIn (swapIn (invertThird k))
  | _,_,_ => id

/-- Exactly the sign triples with one `+` are resonant. -/
def onT (b1 b2 b3 : Bool) : ℂ :=
  if (b1,b2,b3)=(true,false,false) ∨ (b1,b2,b3)=(false,true,false) ∨ (b1,b2,b3)=(false,false,true) then 1 else 0

include p in
theorem width_patternT {A : FreeWaves → ℂ} (c : Continuous A) (b1 b2 b3 : Bool) :
    Tendsto (fun u => widthA ν A u (b1,b2,b3)) (𝓝[>] 0)
      (𝓝 ((π:ℂ)*(onT b1 b2 b3*∫ k,A (patT3 b1 b2 b3 k) ∂ρ))) := by
  have off (s : Signs208) (hs : signs208 s ∉ twoPairs) := offA p c hs
  have l2 : Tendsto (fun u => widthA ν A u (false,true,false)) (𝓝[>] 0)
      (𝓝 ((π:ℂ)*(∫ k,A (swapIn (invertThird k)) ∂ρ))) := by
    simp_rw [swapA]
    exact alignedA p (A:=A ∘ swapIn) (c.comp (by unfold swapIn; fun_prop))
  have l3 : Tendsto (fun u => widthA ν A u (false,false,true)) (𝓝[>] 0)
      (𝓝 ((π:ℂ)*(∫ k,A (lastIn (swapIn (invertThird k))) ∂ρ))) := by
    simp_rw [lastA,swapA]
    exact alignedA p (A:=A ∘ lastIn ∘ swapIn) ((c.comp lastIn_cont).comp (by unfold swapIn; fun_prop))
  cases b1 <;> cases b2 <;> cases b3
  · convert off (false,false,false) (by decide) using 2; simp [onT]
  · convert l3 using 2; simp [onT,patT3]
  · convert l2 using 2; simp [onT,patT3]
  · convert off (false,true,true) (by decide) using 2; simp [onT]
  · convert alignedA p c using 2; simp [onT,patT3]
  · convert off (true,false,true) (by decide) using 2; simp [onT]
  · convert off (true,true,false) (by decide) using 2; simp [onT]
  · convert off (true,true,true) (by decide) using 2; simp [onT]

section
variable {f g1 g2 g3 : SlabWave → ℝ} (c : Continuous f) (c1 : Continuous g1) (c2 : Continuous g2)
    (c3 : Continuous g3) {G1 G2 G3 : ℝ} (p1 : 0 ≤ G1) (p2 : 0 ≤ G2) (p3 : 0 ≤ G3) (bd1 : ∀ k,|g1 k| ≤ G1)
    (bd2 : ∀ k,|g2 k| ≤ G2) (bd3 : ∀ k,|g3 k| ≤ G3)
include p c c1 c2 c3 p1 p2 p3 bd1 bd2 bd3

/-- **The one-pattern three-weight `λ`-identity**: for the signs `(σ_1,σ_2,σ_3)` of the three
weighted legs, `∫fL^σ=\frac{3π}8∫f(k_0)g_1g_2g_3/∏Ω^2∘T_σ\,dρ` on the resonant pattern `T_σ` they
meet (zero unless exactly one sign is `+`). -/
theorem LT_test (b1 b2 b3 : Bool) (hd3 : LegDecay ν b3 (fun x => (g3 x:ℂ))) :
    (∫ k,(f k:ℂ)*LT ν b1 b2 b3 (fun x => (g1 x:ℂ)) (fun x => (g2 x:ℂ)) (fun x => (g3 x:ℂ)) k ∂waveLaw)=
      (3*(π:ℂ)/8)*(onT b1 b2 b3*∫ k,(wT ν f g1 g2 g3 (patT3 b1 b2 b3 k):ℂ) ∂ρ) := by
  have cg1 : Continuous fun x => (g1 x:ℂ) := Complex.continuous_ofReal.comp c1
  have cg2 : Continuous fun x => (g2 x:ℂ) := Complex.continuous_ofReal.comp c2
  have cg3 : Continuous fun x => (g3 x:ℂ) := Complex.continuous_ofReal.comp c3
  have cf : Continuous fun k => (f k:ℂ) := Complex.continuous_ofReal.comp c
  have a := cf.integrable_of_hasCompactSupport (μ:=waveLaw) (HasCompactSupport.of_compactSpace _)
  have b : Integrable (fun k => (f k:ℂ)*LT ν b1 b2 b3 (fun x => (g1 x:ℂ)) (fun x => (g2 x:ℂ))
      (fun x => (g3 x:ℂ)) k) waveLaw :=
    (cf.mul (LT_cont p cg1 cg2 cg3 p1 p2 p3 (cbd bd1) (cbd bd2) (cbd bd3) hd3)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  obtain ⟨e,t,h⟩ := uniformT (b1:=b1) (b2:=b2) p cg1 cg2 cg3 p1 p2 p3 (cbd bd1) (cbd bd2) (cbd bd3) hd3
  have cA : Continuous fun k => (wT ν f g1 g2 g3 k:ℂ) := Complex.continuous_ofReal.comp (wT_cont p c c1 c2 c3)
  refine tendsto_nhds_unique (f:=fun u => ∫ k,(f k:ℂ)*dampT ν b1 b2 b3 (fun x => (g1 x:ℂ)) (fun x => (g2 x:ℂ))
      (fun x => (g3 x:ℂ)) u k ∂waveLaw) (l:=𝓝[>] 0) ?_ ?_
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have q := t.const_mul (∫ k,‖(f k:ℂ)‖ ∂waveLaw)
    rw [mul_zero] at q
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ q
    filter_upwards [self_mem_nhdsWithin] with u (hu : 0<u)
    rw [←integral_sub (dampT_test (f:=fun k => (f k:ℂ)) p cg1 cg2 cg3 p1 p2 p3 (cbd bd1) (cbd bd2) (cbd bd3)
      hd3 cf hu).1 b,←integral_mul_const]
    refine norm_integral_le_of_norm_le (a.norm.mul_const _) (Eventually.of_forall fun k => ?_)
    rw [←mul_sub,norm_mul]
    exact mul_le_mul_of_nonneg_left (h u hu k) (norm_nonneg _)
  · have l := (width_patternT p cA b1 b2 b3).const_mul (3/8:ℂ)
    rw [show (3/8:ℂ)*((π:ℂ)*(onT b1 b2 b3*∫ k,(wT ν f g1 g2 g3 (patT3 b1 b2 b3 k):ℂ) ∂ρ))=
      (3*(π:ℂ)/8)*(onT b1 b2 b3*∫ k,(wT ν f g1 g2 g3 (patT3 b1 b2 b3 k):ℂ) ∂ρ) by ring] at l
    refine l.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact (widthT p c c1 c2 c3 p1 p2 p3 bd1 bd2 bd3 hd3 hu).symm

end

/-! ### The dispersive bound on a weighted leg

For a weight with absolutely summable Fourier series `g=∑_mc_me^{imk}` the coefficients of
`g e^{iσtΩ}/Ω²` are `∑_mc_m` times shifted coefficients of the bare amplitude, so the bare
dispersive bound (`bare_weighted_decay`) carries over with the factor `∑|c_m|`. -/

theorem sAmp_leg (b : Bool) (t : ℝ) (k : SlabWave) : sAmp ν b (t,k)=bareWeightedLeg ν t b k := by
  simp only [sAmp,bareWeightedLeg,legPhase,div_eq_mul_inv]
  congr 3; push_cast; ring

theorem conj_step (a : RelativeStep) (k : SlabWave) : conj (stepWave a k)=stepWave (-a) k := by
  simp only [stepWave,map_mul,← fourier_neg,Prod.fst_neg,Prod.snd_neg]

include p in
/-- **The dispersive bound on a leg with a summable Fourier weight.** -/
theorem legDecay_fourier {c : RelativeStep → ℂ} (hc : Summable fun m => ‖c m‖) {g : SlabWave → ℂ}
    (hg : ∀ k,g k=∑' m,c m*stepWave m k) (b : Bool) : LegDecay ν b g := by
  obtain ⟨C,Cp,d⟩ := bare_weighted_decay p
  refine ⟨(∑' m,‖c m‖)*C+1,by positivity,fun t ht h => ?_⟩
  have hw := dispersion_weight_pos ht
  have e1 : (1+t)^(-(7:ℝ)/6)=(dispersionWeight t)⁻¹ := by
    rw [dispersionWeight,neg_div,Real.rpow_neg (by linarith)]
  have dm : ∀ h',‖∫ k,bareWeightedLeg ν t b k*conj (stepWave h' k) ∂waveLaw‖ ≤ C*(1+t)^(-(7:ℝ)/6) := fun h' => by
    rw [e1,← div_eq_mul_inv,le_div_iff₀ hw,mul_comm]; exact d t ht b h'
  have cb := bare_weighted_cont p t b
  let F : RelativeStep → SlabWave → ℂ := fun m k => c m*(bareWeightedLeg ν t b k*conj (stepWave (h-m) k))
  have hF : ∀ m k,‖F m k‖ ≤ ‖c m‖*(1/ν^2) := fun m k => by
    simp only [F,norm_mul,RCLike.norm_conj,wave_unit205,mul_one]
    exact mul_le_mul_of_nonneg_left (by rw [← sAmp_leg]; exact sAmp_bound p b _) (norm_nonneg _)
  have cF : ∀ m,Continuous (F m) := fun m => continuous_const.mul (cb.mul
    (Complex.continuous_conj.comp (by unfold stepWave; fun_prop)))
  have iF : ∀ m,Integrable (F m) waveLaw := fun m =>
    (cF m).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have sF : Summable fun m => ∫ k,‖F m k‖ ∂waveLaw := by
    refine Summable.of_nonneg_of_le (fun m => integral_nonneg fun _ => norm_nonneg _) (fun m => ?_)
      (hc.mul_right (1/ν^2))
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (integrable_const _)
      (ae_of_all _ (hF m))).trans ?_
    simp
  have ex : localCoefficient (slink ν b g t) 0 h=∑' m,∫ k,F m k ∂waveLaw := by
    rw [integral_tsum_of_summable_integral_norm iF sF]
    unfold localCoefficient slink
    congr 1; funext k
    rw [hg k,sAmp_leg,← tsum_mul_right,← tsum_mul_right]
    congr 1; funext m
    simp only [F,conj_step,neg_sub]
    have sa : stepWave (m+(-h)) k=stepWave m k*stepWave (-h) k := by
      simp only [stepWave,Prod.fst_add,Prod.snd_add,fourier_add]; ring
    rw [show m-h=m+(-h) by abel,sa]; ring
  rw [ex]
  have bm : ∀ m,‖∫ k,F m k ∂waveLaw‖ ≤ ‖c m‖*(C*(1+t)^(-(7:ℝ)/6)) := fun m => by
    simp only [F,integral_const_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left (dm _) (norm_nonneg _)
  have hr : 0 ≤ (1+t)^(-(7:ℝ)/6) := Real.rpow_nonneg (by linarith) _
  have s2 : Summable fun m => ‖c m‖*(C*(1+t)^(-(7:ℝ)/6)) := hc.mul_right _
  calc ‖∑' m,∫ k,F m k ∂waveLaw‖ ≤ ∑' m,‖∫ k,F m k ∂waveLaw‖ :=
        norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) bm s2)
    _ ≤ ∑' m,‖c m‖*(C*(1+t)^(-(7:ℝ)/6)) :=
        (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) bm s2).tsum_le_tsum bm s2
    _=(∑' m,‖c m‖)*C*(1+t)^(-(7:ℝ)/6) := by rw [tsum_mul_right]; ring
    _ ≤ _ := by nlinarith

end
end SlabHeat3D.EulerSum
