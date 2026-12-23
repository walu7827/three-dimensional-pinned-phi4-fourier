import SlabHeat3D.M4RetWidth

/-!
# M4: the weighted return, the continuous representative

dressed.tex, proof of le:lambda, for two weighted legs: insert `e^{-ut}` in the time integral of
`cos(tΩ_0)h_t`, expand into eight sign patterns, remove the width
([width_limitA](SlabHeat3D/M4RetWidth.lean)); "integrable time domination makes the limit uniform
in `k_0`". The result is a continuous function `L_W` of the outer wave whose integral against any
continuous test is the regular resonance measure with the weight `g_1(k_1)g_2(k_2)/∏Ω_i^2` on the
three resonant patterns. Generalizes `loss_time208`, `damp_test208`, `eight_width208`,
`uniform208`, `r23_208`.
-/

namespace SlabHeat3D.EulerSum
open Finset MeasureTheory Set Filter PacketTopology Fin.CommRing Matrix
open scoped Matrix Matrix.Norms.L2Operator Topology Interval
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

open scoped Real NNReal ENNReal ComplexConjugate
variable {ν : ℝ} (p : 0<ν)
local notation "ω" => fun k : SlabWave => bareFrequency ν (0,k)
local notation "μ₀" => volume.restrict (Ioi (0:ℝ))
local notation "ρ" => (regularResonance ν p : Measure FreeWaves)

open private shifted_power from SlabHeat3D.RemoveTimeDamping
open private eight208 from SlabHeat3D.Loss208Signs

def oscW (ν : ℝ) (g1 g2 : SlabWave → ℂ) (t : ℝ) (k : SlabWave) :=
  (Real.cos (t*bareFrequency ν (0,k)):ℂ)*hW ν g1 g2 t k

/-- The continuous representative `L_W(k)=3∫_0^∞cos(tΩ(k))h^W_t(k)dt`. -/
def LW (ν : ℝ) (g1 g2 : SlabWave → ℂ) (k : SlabWave) := 3*(∫ t in Ioi (0:ℝ),oscW ν g1 g2 t k)

def dampW (ν : ℝ) (g1 g2 : SlabWave → ℂ) (u : ℝ) (k : SlabWave) :=
  3*(∫ t in Ioi (0:ℝ),(Real.exp (-u*t):ℂ)*oscW ν g1 g2 t k)

/-- The weight `F/∏Ω^2` on the free waves. -/
def wW (ν : ℝ) (F : FreeWaves → ℂ) (k : FreeWaves) :=
  F k / ((bareFrequency ν (0,k.2.1):ℂ)^2*(bareFrequency ν (0,k.2.2):ℂ)^2*
    (bareFrequency ν (0,lastWave k):ℂ)^2)

variable {g1 g2 : SlabWave → ℂ} {G1 G2 : ℝ} {f : SlabWave → ℂ}

include p in
theorem wW_cont {F : FreeWaves → ℂ} (c : Continuous F) : Continuous (wW ν F) := by
  have w : Continuous (fun k => (ω k:ℂ)) :=
    Complex.continuous_ofReal.comp ((dispersion_cont ν).comp (continuous_const.prodMk continuous_id))
  have b (k) : (ω k:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (bare_frequency_pos p _).ne'
  exact c.div
    ((((w.comp continuous_snd.fst).pow 2).mul ((w.comp continuous_snd.snd).pow 2)).mul
      ((w.comp last_wave_cont).pow 2)) (fun k =>
        mul_ne_zero (mul_ne_zero (pow_ne_zero _ (b _)) (pow_ne_zero _ (b _))) (pow_ne_zero _ (b _)))

section
variable (c1 : Continuous g1) (c2 : Continuous g2) (p1 : 0 ≤ G1) (p2 : 0 ≤ G2)
    (b1 : ∀ k,‖g1 k‖ ≤ G1) (b2 : ∀ k,‖g2 k‖ ≤ G2)
include p c1 c2 p1 p2 b1 b2

theorem oscW_cont : Continuous (fun x : ℝ × SlabWave => oscW ν g1 g2 x.1 x.2) := by
  have w : Continuous ω := (dispersion_cont ν).comp (continuous_const.prodMk continuous_id)
  exact (Complex.continuous_ofReal.comp (Real.continuous_cos.comp
    (continuous_fst.mul (w.comp continuous_snd)))).mul (hW_cont p c1 c2 p1 p2 b1 b2)

theorem majorantW :
    ∃ b : ℝ → ℝ,Integrable b μ₀ ∧ ∀ t,0<t → ∀ k,‖oscW ν g1 g2 t k‖≤b t := by
  obtain ⟨C,_,h⟩ := hW_decay p c1 c2 p1 p2 b1 b2
  refine ⟨_,(shifted_power (by norm_num : -(7:ℝ)/6 < -1)).const_mul C,fun t ht k => ?_⟩
  rw [oscW,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)).trans (h t ht.le k)

/-- **Continuity of the representative.** -/
theorem LW_cont : Continuous (LW ν g1 g2) := by
  obtain ⟨b,i,h⟩ := majorantW p c1 c2 p1 p2 b1 b2
  have c := oscW_cont p c1 c2 p1 p2 b1 b2
  refine continuous_const.mul (continuous_of_dominated (bound:=b)
    (fun k => (c.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable) ?_ i ?_)
  · intro k
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact h t ht k
  · exact ae_of_all _ fun t => c.comp (continuous_const.prodMk continuous_id)

theorem dampW_test (c : Continuous f) {u : ℝ} (hu : 0<u) :
    Integrable (fun k => f k*dampW ν g1 g2 u k) waveLaw ∧
    (∫ k,f k*dampW ν g1 g2 u k ∂waveLaw)=
      3*(∫ t in Ioi (0:ℝ),(Real.exp (-u*t):ℂ)*(∫ k,f k*oscW ν g1 g2 t k ∂waveLaw)) := by
  obtain ⟨b,i,h⟩ := majorantW p c1 c2 p1 p2 b1 b2
  let F := fun t k => (Real.exp (-u*t):ℂ)*(f k*oscW ν g1 g2 t k)
  have a : Continuous (Function.uncurry F) :=
    (show Continuous (fun z : ℝ × SlabWave => (Real.exp (-u*z.1):ℂ)) by fun_prop).mul
      ((c.comp continuous_snd).mul (oscW_cont p c1 c2 p1 p2 b1 b2))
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
  have e : (fun k => f k*dampW ν g1 g2 u k)=fun k => 3*(∫ t,F t k ∂μ₀) := by
    funext k
    simp only [dampW,F,←integral_const_mul]
    congr 1
    funext t
    ring
  rw [e,integral_const_mul,←integral_integral_swap v]
  refine ⟨v.integral_prod_right.const_mul _,?_⟩
  simp only [F,integral_const_mul]

end

include p in
theorem expandW (f : SlabWave → ℂ) (t : ℝ) (k : FreeWaves) :
    (f k.1*(Real.cos (t*ω k.1):ℂ))*wlink ν g1 t (0,k.2.1)*wlink ν g2 t (0,k.2.2)*
      link205 ν t (0,lastWave k)=
      (1/8:ℂ)*∑ s : Signs208,(Real.cos (t*wavePhase ν 0 k (signs208 s)):ℂ)*
        wW ν (fun k => f k.1*g1 k.2.1*g2 k.2.2) k := by
  have e (s : Signs208) : t*wavePhase ν 0 k (signs208 s)=
      t*ω k.1+waveSign s.1*(t*ω k.2.1)+waveSign s.2.1*(t*ω k.2.2)+
        waveSign s.2.2*(t*ω (lastWave k)) := by
    simp [wavePhase,Fin.sum_univ_four,signs208,closedWaves,show waveSign true=1 from rfl]
    ring
  simp_rw [e]
  rw [←sum_mul,←Complex.ofReal_sum,eight208]
  simp only [wlink,link_cos205 p,wW,Complex.ofReal_mul,Complex.ofReal_ofNat,div_eq_mul_inv,mul_inv]
  ring

section
variable (c1 : Continuous g1) (c2 : Continuous g2) (p1 : 0 ≤ G1) (p2 : 0 ≤ G2)
    (b1 : ∀ k,‖g1 k‖ ≤ G1) (b2 : ∀ k,‖g2 k‖ ≤ G2)
include p c1 c2 p1 p2 b1 b2

theorem eight_widthW (c : Continuous f) {u : ℝ} (hu : 0<u) :
    (∫ k,f k*dampW ν g1 g2 u k ∂waveLaw)=
      (3/8:ℂ)*∑ s,widthA ν (wW ν (fun k => f k.1*g1 k.2.1*g2 k.2.2)) u s := by
  set A := wW ν (fun k => f k.1*g1 k.2.1*g2 k.2.2)
  let φ := fun s k => wavePhase ν 0 k (signs208 s)
  let g := fun s (t : ℝ) k => (Real.cos (t*φ s k):ℂ)*A k
  have a : Continuous A := wW_cont p ((c.comp continuous_fst).mul (c1.comp continuous_snd.fst) |>.mul
    (c2.comp continuous_snd.snd))
  have i := a.integrable_of_hasCompactSupport (μ:=freeLaw) (HasCompactSupport.of_compactSpace _)
  have e (t : ℝ) : (∫ k,f k*oscW ν g1 g2 t k ∂waveLaw)=
      (1/8:ℂ)*∑ s,∫ k,g s t k ∂freeLaw := by
    have w : Continuous ω := (dispersion_cont ν).comp (continuous_const.prodMk continuous_id)
    have q := tri_test (f:=fun k => f k*(Real.cos (t*ω k):ℂ)) (c.mul (Complex.continuous_ofReal.comp
      (Real.continuous_cos.comp ((continuous_const (y:=t)).mul w))))
      (wlink_cont p c1).curry_right (wlink_cont p c2).curry_right (link_cont205 p).curry_right
      (by positivity) (by positivity) (by positivity : (0:ℝ) ≤ 1/ν^2)
      (wlink_bound p b1 t) (wlink_bound p b2 t) (link_bound205 p t)
    simp only [oscW,hW,←mul_assoc]
    rw [q]
    simp_rw [expandW p]
    rw [integral_const_mul,integral_finset_sum]
    · intro s _
      exact ((Complex.continuous_ofReal.comp (Real.continuous_cos.comp
        (continuous_const.mul (wave_phase_cont ν 0 (signs208 s))))).mul a).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
  rw [(dampW_test p c1 c2 p1 p2 b1 b2 c hu).2]
  simp_rw [e,mul_left_comm (Complex.ofReal _) (1/8:ℂ),Finset.mul_sum _ _ (Complex.ofReal _)]
  rw [integral_const_mul,integral_finset_sum _ (fun s _ =>
    damped_average_integrable i (wave_phase_cont ν 0 (signs208 s)) hu)]
  have z (s) := damped_average_eq i (wave_phase_cont ν 0 (signs208 s)) hu
  simp only [z,widthA]
  ring

theorem uniformW :
    ∃ e : ℝ → ℝ,Tendsto e (𝓝[>] 0) (𝓝 0) ∧ ∀ u,0<u → ∀ k,
      ‖dampW ν g1 g2 u k-LW ν g1 g2 k‖≤e u := by
  obtain ⟨b,i,h⟩ := majorantW p c1 c2 p1 p2 b1 b2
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
  refine ⟨fun u => 3*((∫ t,b t ∂μ₀)-(∫ t,d u t*b t ∂μ₀)),?_,fun u hu k => ?_⟩
  · simpa only [sub_self,mul_zero] using ((tendsto_const_nhds (x:=∫ t,b t ∂μ₀)).sub v).const_mul (3:ℝ)
  let F := fun t => oscW ν g1 g2 t k
  have c : Continuous F := (oscW_cont p c1 c2 p1 p2 b1 b2).curry_left
  have m : Integrable F μ₀ := i.mono' c.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => h t ht k)
  have n : Integrable (fun t => (d u t:ℂ)*F t) μ₀ := by
    refine m.norm.mono' (show Continuous (fun t => (d u t:ℂ)*F t) by unfold d; fun_prop).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (show 0≤d u t from (Real.exp_pos _).le)]
    exact mul_le_of_le_one_left (norm_nonneg _) (a u t hu ht)
  dsimp only
  rw [LW,dampW,←mul_sub,norm_mul,show ‖(3:ℂ)‖=(3:ℝ) by norm_num,
    ←integral_sub n m,←integral_sub (f:=b) (g:=fun t => d u t*b t) i (j u hu)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine norm_integral_le_of_norm_le (i.sub (j u hu)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change ‖(d u t:ℂ)*F t-F t‖≤b t-d u t*b t
  rw [norm_sub_rev,show F t-(d u t:ℂ)*F t=((1-d u t:ℝ):ℂ)*F t by push_cast; ring,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr (a u t hu ht)),show b t-d u t*b t=(1-d u t)*b t by ring]
  exact mul_le_mul_of_nonneg_left (h t ht k) (sub_nonneg.mpr (a u t hu ht))

/-- **The weighted `λ`-identity**: for every continuous outer test `f`,
`∫fL_W=(3π/8)∑_{three resonant patterns}∫f(k_0)g_1g_2/∏Ω^2dρ`. -/
theorem LW_test (c : Continuous f) :
    (∫ k,f k*LW ν g1 g2 k ∂waveLaw)=
      (3*(π:ℂ)/8)*((∫ k,wW ν (fun k => f k.1*g1 k.2.1*g2 k.2.2) (invertThird k) ∂ρ)+
        (∫ k,wW ν (fun k => f k.1*g1 k.2.1*g2 k.2.2) (swapIn (invertThird k)) ∂ρ)+
        ∫ k,wW ν (fun k => f k.1*g1 k.2.1*g2 k.2.2) (lastIn (swapIn (invertThird k))) ∂ρ) := by
  have a := c.integrable_of_hasCompactSupport (μ:=waveLaw) (HasCompactSupport.of_compactSpace _)
  have b : Integrable (fun k => f k*LW ν g1 g2 k) waveLaw :=
    (c.mul (LW_cont p c1 c2 p1 p2 b1 b2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  obtain ⟨e,t,h⟩ := uniformW p c1 c2 p1 p2 b1 b2
  have cA : Continuous (wW ν (fun k => f k.1*g1 k.2.1*g2 k.2.2)) :=
    wW_cont p ((c.comp continuous_fst).mul (c1.comp continuous_snd.fst) |>.mul (c2.comp continuous_snd.snd))
  refine tendsto_nhds_unique (f:=fun u => ∫ k,f k*dampW ν g1 g2 u k ∂waveLaw)
    (l:=𝓝[>] 0) ?_ ((width_limitA p cA).congr' ?_)
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have q := t.const_mul (∫ k,‖f k‖ ∂waveLaw)
    rw [mul_zero] at q
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ q
    filter_upwards [self_mem_nhdsWithin] with u (hu : 0<u)
    rw [←integral_sub (dampW_test p c1 c2 p1 p2 b1 b2 c hu).1 b,←integral_mul_const]
    refine norm_integral_le_of_norm_le (a.norm.mul_const _) (Eventually.of_forall fun k => ?_)
    rw [←mul_sub,norm_mul]
    exact mul_le_mul_of_nonneg_left (h u hu k) (norm_nonneg _)
  · filter_upwards [self_mem_nhdsWithin] with u hu
    exact (eight_widthW p c1 c2 p1 p2 b1 b2 c hu).symm

end

end
end SlabHeat3D.EulerSum
